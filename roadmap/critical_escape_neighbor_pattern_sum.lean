import roadmap.critical_escape_neighbor_horizon
import roadmap.critical_escape_quarter_pattern_sum

/-! # The explicit signed tree-word sum after the four boundary-neighbor savings

The remaining deficit-two patterns have best effective count sixteen through twenty.
The lower location cutoffs can depend on either of the two measured incidence counts. -/

open Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins
open private escape_length_decay from roadmap.critical_escape_minimum_stratum
open private location_weight_tendsto from roadmap.critical_escape_quarter_incidence_horizon

/-- Both effective incidence tests and both location cutoffs on the actual pattern. -/
abbrev quarterNeighborHorizonFits (δ₀ δ : ℕ → ℝ) (T d s : ℕ)
    {ts : Fin (4*((s-2+1)+2)) → DerivationTree} (p : TraceOverlapPattern (Shapes ts)) : Prop :=
  quarterIncidenceHorizonFits δ₀ T d s p ∧ bestTailExponent p ∈ Finset.Icc 16 20 ∧
    ⌊(d:ℝ)^(δ (bestTailExponent p))⌋₊ ≤ s

/-- Remaining nonnegative label and contraction weight of one chronological tree word. -/
noncomputable def quarterNeighborWordMass (δ₀ δ : ℕ → ℝ) (T d m s : ℕ)
    (ts : Fin (4*((s-2+1)+2)) → DerivationTree) : ℝ :=
  ∑ p : TraceOverlapPattern (Shapes ts),
    if quarterNeighborHorizonFits δ₀ δ T d s p ∧
        recoveredPatternSector ts (fun _ => false) (alternatingFlip 2) p ∧ HasPairedDegrees p then
      actualWickLabelFactor ts d m p * (2:ℝ)^doubleDegreeCells p else 0

theorem quarterNeighborWordMass_nonneg (δ₀ δ : ℕ → ℝ) (T d m s : ℕ)
    (ts : Fin (4*((s-2+1)+2)) → DerivationTree) : 0 ≤ quarterNeighborWordMass δ₀ δ T d m s ts :=
  Finset.sum_nonneg fun p _ => ite_nonneg (mul_nonneg (actualWickLabelFactor_nonneg ts d m p) (by positivity)) le_rfl

/-- The filtered signed word sum with exact physical pattern multiplicities. -/
noncomputable def quarterNeighborPatternSum (δ₀ δ : ℕ → ℝ) (T d m s : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ w : Fin (4*((s-2+1)+2)) → f.support,
    (∏ i, f (w i).val) * quarterNeighborWordMass δ₀ δ T d m s (fun i => (w i).val)

theorem quarterNeighborPatternSum_eq_uncentered (δ₀ δ : ℕ → ℝ) (T d m s : ℕ) (hd : 0< d) (f : DerivationTree →₀ ℝ) :
    quarterNeighborPatternSum δ₀ δ T d m s f =
    ∑ X : SupportedOriginalWickInput f (4*((s-2+1)+2)),
      if quarterNeighborHorizonFits δ₀ δ T d s X.pattern then collisionFourthTerm d m (fun _ => false) X else 0 := by
  let P := fun (w : Fin (4*((s-2+1)+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val))) =>
    quarterNeighborHorizonFits δ₀ δ T d s p
  have hP (w p) (h : P w p) : (dimensionDeficit (fun i => (w i).val) p).toNat = 2 := h.1.1.1
  have hw := uncentered_minimum_fourth_eq_pattern_sum (n:=s-2+1) (m:=m) hd f P hP
  symm
  unfold quarterNeighborPatternSum
  convert hw using 1
  · apply Finset.sum_congr rfl
    intro X _
    split_ifs <;> simp_all only [P]
  · apply Finset.sum_congr rfl
    intro w _
    rw [quarterNeighborWordMass, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> simp_all only [P,mul_zero,mul_assoc]

/-- Finite absolute bound on the change in the explicit signed sum. -/
theorem quarter_neighbor_discarded_abs (δ₀ δ : ℕ → ℝ) {T d m S s : ℕ}
    (hd : 0< d) (f : DerivationTree →₀ ℝ) (hs : ∀t∈f.support,t.cost ≤ S) (hs2 : 2 ≤ s) (hJ : s < levels (1/4) d) :
    |quarterPatternSum δ₀ T d m s f - quarterNeighborPatternSum δ₀ δ T d m s f| ≤
      ∑k∈Finset.Icc 15 20, if k=15 ∨ s < ⌊(d:ℝ)^(δ k)⌋₊ then
        bestSparseVolumeFourth 2 k d m (s-2+1) (suffixVolumeCap (1/4) d S) f else 0 := by
  let K := Finset.Icc 15 20
  let loc k := k=15 ∨ s < ⌊(d:ℝ)^(δ k)⌋₊
  let q (k : ℕ) (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*((s-2+1)+2))) :=
    if loc k ∧ everyGroupVolume (suffixVolumeCap (1/4) d S) (alternatingFlip 2) X.trees ∧
      (dimensionDeficit X.trees X.pattern).toNat=2 ∧ bestTailExponent X.pattern ≤ k
    then |collisionFourthTerm d m C X| else 0
  have hq k C X : 0 ≤ q k C X := by dsimp [q]; split_ifs <;> simp
  have heq : (∑k∈K, if loc k then bestSparseVolumeFourth 2 k d m (s-2+1) (suffixVolumeCap (1/4) d S) f else 0) =
        ∑ C, ∑ X, ∑k∈K, q k C X := by
    calc
      _ = ∑k∈K, ∑ C, ∑ X, q k C X := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases he : loc k
        · simp [he,q,bestSparseVolumeFourth]
        · simp [he,q]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro C _
        rw [Finset.sum_comm]
  rw [heq,←quarterIncidenceHorizonStratum_eq_pattern_sum _ _ _ _ _ hd,quarterNeighborPatternSum_eq_uncentered _ _ _ _ _ _ hd]
  apply le_trans _ (Finset.single_le_sum (f:=fun C => ∑X, ∑k∈K,q k C X)
    (fun C _ => Finset.sum_nonneg fun X _ => Finset.sum_nonneg fun k _ => hq k C X)
    (Finset.mem_univ (fun _ => false)))
  unfold quarterIncidenceHorizonStratum
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro X _
  have h0 : 0 ≤ ∑k∈K, q k (fun _ => false) X := Finset.sum_nonneg fun k _ => hq k _ X
  by_cases h : quarterIncidenceHorizonFits δ₀ T d s X.pattern
  · rw [ite_eq_left h]
    by_cases hnew : quarterNeighborHorizonFits δ₀ δ T d s X.pattern
    · simpa only [ite_eq_left hnew,sub_self,abs_zero] using h0
    rw [ite_eq_right hnew,sub_zero]
    by_cases hv : collisionFourthTerm d m (fun _ => false) X=0
    · simpa [hv] using h0
    let e := bestTailExponent X.pattern
    have hz := h.1.1
    change (dimensionDeficit X.trees X.pattern).toNat=2 at hz
    have he : e ≤ 20 := live_bestTailExponent_le (fun _ => false) X hv (z:=2) (by omega)
    let k := max 15 e
    have hmem : k∈K := Finset.mem_Icc.mpr ⟨le_max_left ..,max_le (by decide) he⟩
    have hk : loc k := by
      by_cases hlo : e ≤ 15
      · exact Or.inl (max_eq_left hlo)
      have hk' : k=e := max_eq_right (by omega)
      rw [show loc k ↔ k=15 ∨ s < ⌊(d:ℝ)^(δ k)⌋₊ from Iff.rfl,hk']
      exact Or.inr (lt_of_not_ge fun hloc => hnew ⟨h,Finset.mem_Icc.mpr ⟨by omega,he⟩,hloc⟩)
    have hfit := everySuffixFits_volume hs (show s-2+2 < levels (1/4) d by omega) (alternatingFlip 2) X.1 h.1.2.1.1
    have hterm : q k (fun _ => false) X = |collisionFourthTerm d m (fun _ => false) X| := ite_eq_left ⟨hk,hfit,hz,le_max_right ..⟩
    exact hterm ▸ Finset.single_le_sum (fun j _ => hq j _ X) hmem
  · rw [ite_eq_right h,ite_eq_right (fun hh => h hh.1),sub_self,abs_zero]
    exact h0

/-- The difference between the previous signed tree-word sum and the new one
has a summable fourth-root bound, uniformly for every choice of the head-cost cutoff. -/
theorem calibrated_quarter_neighbor_discarded {β : ℝ} (δ₀ δ : ℕ → ℝ)
    (hδ : ∀ k ∈ Finset.Icc 16 20, 0 ≤ δ k ∧ 96*δ k+(k:ℝ)<24)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    let f := retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size
    let L (d : ℕ) := max 2 ⌊(d:ℝ)^β⌋₊
    ∃ b : ℕ → ℕ → ℝ,
      (∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico (L d) (levels (1/4) d), ∀ T,
        0 ≤ b d s ∧ |quarterPatternSum δ₀ T d (m d) s (f d) -
          quarterNeighborPatternSum δ₀ δ T d (m d) s (f d)| ≤ (b d s)^4) ∧
      Tendsto (fun d : ℕ => ∑s∈Finset.Ico (L d) (levels (1/4) d), b d s) atTop (𝓝 0) := by
  dsimp only
  let K := Finset.Icc 15 20
  let S := (witness (ε:=1/4) (by norm_num) (by norm_num)).size
  let N d := suffixVolumeCap (1/4) d (S d)
  let f := retainedWith (1/4) c S
  let L (d : ℕ) := max 2 ⌊(d:ℝ)^β⌋₊
  let D k := if k=15 then (1/12:ℝ) else δ k
  have hD (k : ℕ) (hk : k∈K) : 0 ≤ D k ∧ 96*D k+(k:ℝ)<24 := by
    by_cases he : k=15
    · subst k; norm_num [D]
    · obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
      simpa [D,he] using hδ k (Finset.mem_Icc.mpr ⟨by omega,hu⟩)
  have per (k : ℕ) (hk : k∈K) := calibrated_quarter_best_decay
    ((Finset.mem_Icc.mp hk).2.trans (by decide : 20≤22)) (hD k hk).1 (hD k hk).2 fam
  let p (k : ℕ) := if hk : k∈K then (per k hk).choose else 0
  have hp k (hk : k∈K) : D k < p k := by simpa [p,hk] using (per k hk).choose_spec.1
  have hdec : ∀ᶠ d : ℕ in atTop, ∀k∈K, ∀n, bestSparseVolumeFourth 2 k d (m d) n (N d) (f d) ≤ 2*(d:ℝ)^(-4*p k) := by
    apply (eventually_all_finset _).mpr
    intro k hk
    simpa [p,hk,N,f,S] using (per k hk).choose_spec.2
  let w (k d s : ℕ) := if k=15 ∨ s < ⌊(d:ℝ)^(δ k)⌋₊ then (d:ℝ)^(-p k) else 0
  let B (d s : ℕ) := ∑k∈K,w k d s
  have hw k d s : 0 ≤ w k d s := by dsimp [w]; split_ifs <;> positivity
  refine ⟨fun d s => 2*B d s,?_,?_⟩
  · filter_upwards [hdec,calibrated_profile_inputs (by norm_num) (by norm_num) fam] with
      d hd ⟨hd0,_,_,_,hs,_,_⟩ s hloc T
    obtain ⟨hsL,hsJ⟩ := Finset.mem_Ico.mp hloc
    have hB : 0 ≤ B d s := Finset.sum_nonneg fun k _ => hw k d s
    refine ⟨by positivity,(quarter_neighbor_discarded_abs δ₀ δ hd0 (f d) hs ((le_max_left ..).trans hsL) hsJ).trans ?_⟩
    have hsum := Finset.sum_le_sum (s:=K) (fun k hk => show
        (if k=15 ∨ s < ⌊(d:ℝ)^(δ k)⌋₊ then bestSparseVolumeFourth 2 k d (m d) (s-2+1) (N d) (f d) else 0) ≤ 2*(B d s)^4 by
      have hle : w k d s ≤ B d s := Finset.single_le_sum (fun j _ => hw j d s) hk
      apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw k d s) hle 4) (by norm_num : (0:ℝ) ≤ 2))
      dsimp only [w]
      split_ifs
      · apply (hd k hk _).trans_eq
        rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d)]
        congr 2
        ring
      · simp)
    apply hsum.trans
    rw [Finset.sum_const,show K.card=6 by decide,nsmul_eq_mul,mul_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [pow_nonneg hB 4]
  · have ht := tendsto_finsetSum K (fun k hk => show Tendsto
        (fun d => ∑s∈Finset.Ico (L d) (levels (1/4) d),w k d s) atTop (𝓝 0) by
      by_cases he : k=15
      · have hp' : exponent (1/4) < p k := by rw [show exponent (1/4) = 1/12 by norm_num [exponent]]; simpa [D,he] using hp k hk
        have hfull := escape_length_decay (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) hp'
        simp only [w,show k=15 from he, true_or,ite_true]
        subst k
        apply squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => by positivity) _ hfull
        intro d
        exact Finset.sum_le_sum_of_subset_of_nonneg ((show Finset.Ico (L d) (levels (1/4) d) ⊆ Finset.Ico 2 (levels (1/4) d) from
          fun _ ha => Finset.mem_Ico.mpr ⟨(le_max_left ..).trans (Finset.mem_Ico.mp ha).1,(Finset.mem_Ico.mp ha).2⟩))
          (fun _ _ _ => by positivity)
      · simpa only [w,he,false_or] using location_weight_tendsto (by simpa [D,he] using hp k hk) L (levels (1/4)))
    simp only [Finset.sum_const_zero] at ht
    have he (d : ℕ) : (∑s∈Finset.Ico (L d) (levels (1/4) d), 2*B d s) =
        2*(∑k∈K,∑s∈Finset.Ico (L d) (levels (1/4) d),w k d s) := by
      dsimp only [B]; rw [←Finset.mul_sum,Finset.sum_comm (s:=Finset.Ico _ _) (t:=K)]
    change Tendsto (fun d => ∑s∈Finset.Ico (L d) (levels (1/4) d), 2*B d s) _ _
    simpa only [he,add_zero,mul_zero] using ht.const_mul 2

/-- The removed terms admit a nonnegative fourth-root bound summable across the
entire late location interval. The new signed task uses only counts 16 through 20. -/
theorem calibrated_quarter_escape_of_neighbor_pattern_sum {α β : ℝ} (hα : 0 ≤ α) (hpow : 57*α < 1)
    (hβ : 0 ≤ β) (hβ' : β < 1/28) (δ₀ δ : ℕ → ℝ)
    (hδ₀ : ∀ k ∈ Finset.Icc 16 22, 0 ≤ δ₀ k ∧ 96*δ₀ k+(k:ℝ)<24)
    (hδ : ∀ k ∈ Finset.Icc 16 20, 0 ≤ δ k ∧ 96*δ k+(k:ℝ)<24)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    (b : ℕ → ℕ → ℝ)
    (hb : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d), 0 ≤ b d s ∧
      quarterNeighborPatternSum δ₀ δ ⌊(d:ℝ)^α⌋₊ d (m d) s
        (retainedWith (1/4) c (witness (ε:=1/4) (by norm_num) (by norm_num)).size d) ≤ (b d s)^4)
    (hlim : Tendsto (fun d : ℕ => ∑ s ∈ Finset.Ico (max 2 ⌊(d:ℝ)^β⌋₊) (levels (1/4) d), b d s) atTop (𝓝 0)) :
    RandomEscapeGood (1/4) m c (witness (ε:=1/4) (by norm_num) (by norm_num)).size := by
  obtain ⟨w,hw,hW⟩ := calibrated_quarter_neighbor_discarded (β:=β) δ₀ δ hδ fam
  apply calibrated_quarter_escape_of_pattern_sum hα hpow hβ hβ' δ₀ hδ₀ fam (fun d s => 2*(b d s+w d s))
  · filter_upwards [hb,hw] with d h h' s hs
    obtain ⟨hb0,hv⟩ := h s hs
    obtain ⟨hw0,he⟩ := h' s hs ⌊(d:ℝ)^α⌋₊
    have h₁ := pow_le_pow_left₀ hb0 (le_add_of_nonneg_right hw0 : b d s ≤ b d s+w d s) 4
    have h₂ := pow_le_pow_left₀ hw0 (le_add_of_nonneg_left hb0 : w d s ≤ b d s+w d s) 4
    refine ⟨by positivity,?_⟩
    rw [mul_pow]
    linarith only [(le_abs_self _).trans he,hv,h₁,h₂,pow_nonneg (add_nonneg hb0 hw0) 4]
  · simpa only [←Finset.mul_sum,Finset.sum_add_distrib,add_zero,mul_zero] using (hlim.add hW).const_mul 2

end EllipsoidFitting.Roadmap.ProfileEscape
