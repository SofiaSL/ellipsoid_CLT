import roadmap.critical_escape_quarter_pattern_sum
import roadmap.critical_escape_neighbor_pattern_sum
import roadmap.critical_quarter_head_payment
import graph.finite.label.deficit

/-! # A summable bound for the explicit signed tree-word sum

The fourteen-incidence bound gives decay with every exponent strictly below
five twelfths for the full signed word sum. Its fourth root is summable over
the quarter horizon, which proves horizontal escape at both calibrated samples.

At deficit two the power-label weight of a pattern with `r` row classes is
`(m/d²)^r / d`. The signed error from replacing the two falling factorials
by this weight has a summable fourth root through the full quarter horizon.
-/

open Filter Topology
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ProfileEscape
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin OriginalEstimatesProof
  OriginalEstimatesProof.ActualMixedCollision OriginalEstimatesProof.CorePhysical HorizontalPins

private noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- Power-label contribution at deficit two, before the Wick multiplicity. -/
noncomputable def quarterAspectWeight {k : ℕ} {ts : Fin k → DerivationTree}
    (p : TraceOverlapPattern (Shapes ts)) (d m : ℕ) : ℝ :=
  ((m : ℝ)/(d : ℝ)^2)^(Nat.card (Quotient p.square)) / d

private theorem aspect_weight_eq_power {k d m : ℕ} (hd : 0 < d) (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (hz : dimensionDeficit ts p = 2) :
    quarterAspectWeight p d m = (m:ℝ)^Nat.card (Quotient p.square) * (d:ℝ)^Nat.card (Quotient p.circle) *
      (d:ℝ)⁻¹^(2*∑ i,(ts i).cost) := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h : 2 * ∑ i,(ts i).cost = 2*Nat.card (Quotient p.square) + Nat.card (Quotient p.circle) + 1 := by
    unfold dimensionDeficit at hz
    omega
  simp only [quarterAspectWeight,h,inv_pow,pow_add,pow_one,div_pow,pow_mul]
  field_simp

theorem quarter_actual_eq_aspect_weight {k d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (ts : Fin k → DerivationTree) (p : TraceOverlapPattern (Shapes ts)) (hz : dimensionDeficit ts p = 2) :
    actualWickLabelFactor ts d m p = quarterAspectWeight p d m *
      finiteLabelFactor d m (Nat.card (Quotient p.circle)) (Nat.card (Quotient p.square)) := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [aspect_weight_eq_power hd ts p hz]
  unfold actualWickLabelFactor finiteLabelFactor finiteLabelRatio
  field_simp

private theorem total_cost_of_group_volume {n N : ℕ} (ts : Fin (4*(n+2)) → DerivationTree)
    (flip : Fin 4 → Bool) (hv : everyGroupVolume N flip ts) : (∑ a,(ts a).cost) ≤ 4*N := by
  rw [←finProdFinEquiv.sum_comp (fun a => (ts a).cost),Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (g:=fun _ => N) fun i _ => ?_).trans_eq (by simp)
  have he : (∑ j, (ts (finProdFinEquiv (i,j))).cost) = ∑ j,(unflattenOriented flip ts i j).cost := by
    cases h : flip i
    · simp [unflattenOriented,h]
    · simp only [unflattenOriented,h,ite_true]
      exact (Equiv.sum_comp Fin.revPerm (fun j => (ts (finProdFinEquiv (i,j))).cost)).symm
  rw [he,Fin.sum_univ_succ]
  obtain ⟨h1,h2⟩ := hv i
  omega

private theorem finite_weight_error {n N d m : ℕ} (hd : 0 < d) (hm : d ≤ m)
    {ts : Fin (4*(n+2)) → DerivationTree} {p : TraceOverlapPattern (Shapes ts)}
    (hv : everyGroupVolume N (alternatingFlip 2) ts) (hz : dimensionDeficit ts p = 2)
    {η : ℝ} (hη : 128*(N:ℝ)^2 / d ≤ η) (hsmall : η ≤ 1/2) :
    |actualWickLabelFactor ts d m p - quarterAspectWeight p d m| ≤
      (2*η)*actualWickLabelFactor ts d m p := by
  let L := finiteLabelFactor d m (Nat.card (Quotient p.circle)) (Nat.card (Quotient p.square))
  let w := quarterAspectWeight p d m
  have hw : 0 ≤ w := by dsimp [w,quarterAspectWeight]; positivity
  have hcost := total_cost_of_group_volume ts _ hv
  have hdef := hz
  unfold dimensionDeficit at hdef
  have hr : (Nat.card (Quotient p.square):ℝ) ≤ 8*N := by exact_mod_cast (show Nat.card (Quotient p.square) ≤ 8*N by omega)
  have hc : (Nat.card (Quotient p.circle):ℝ) ≤ 8*N := by exact_mod_cast (show Nat.card (Quotient p.circle) ≤ 8*N by omega)
  have hL := finiteLabelFactor_deficit_le hd (hd.trans_le hm) (Nat.card (Quotient p.circle)) (Nat.card (Quotient p.square))
  have hpay : 1-L ≤ η := by
    apply hL.2.trans
    apply le_trans _ hη
    have h₁ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2) (by positivity : 0 ≤ (d:ℝ))
    have h₂ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr 2) (by positivity : 0 ≤ (m:ℝ))
    have h₃ := div_le_div_of_nonneg_left (sq_nonneg (8*(N:ℝ))) (by exact_mod_cast hd : (0:ℝ) < d) (by exact_mod_cast hm : (d:ℝ) ≤ m)
    exact ((add_le_add h₁ (h₂.trans h₃)).trans_eq (by ring))
  have hpos : 0 ≤ η := hL.1.trans hpay
  have hprod := mul_nonneg hpos (show 0 ≤ 2*L-1 by linarith)
  have hab : actualWickLabelFactor ts d m p = w*L := quarter_actual_eq_aspect_weight hd (hd.trans_le hm) ts p hz
  rw [hab]
  change |w*L-w| ≤ _
  rw [show w*L-w = -(w*(1-L)) by ring,abs_neg,abs_of_nonneg (mul_nonneg hw hL.1)]
  calc
    _ ≤ w*(2*η*L) := mul_le_mul_of_nonneg_left (by linarith) hw
    _ = _ := by ring

/-- The same signed tree-word sum with an exact power of the aspect ratio per
row class. All sector, cost, endpoint and location tests are retained. -/
noncomputable def quarterAspectSum (δ : ℕ → ℝ) (T d m s : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ w : Fin (4*((s-2+1)+2)) → f.support, ∑ p : TraceOverlapPattern (Shapes (fun i => (w i).val)),
    if quarterIncidenceHorizonFits δ T d s p ∧
        recoveredPatternSector (fun i => (w i).val) (fun _ => false) (alternatingFlip 2) p ∧ HasPairedDegrees p then
      (∏ i, f (w i).val) * quarterAspectWeight p d m * (2:ℝ)^doubleDegreeCells p
    else 0

private theorem sum_patterns_as_witnesses {k : ℕ} (f : DerivationTree →₀ ℝ)
    (g : ∀ w : Fin k → f.support, TraceOverlapPattern (Shapes (fun i => (w i).val)) → ℝ) :
    (∑ w, ∑ p, g w p * (overlapContractionCount p:ℝ)) =
      ∑ X : SupportedOriginalWickInput f k, g X.1 X.pattern := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  change _ = ∑ _ : OverlapWickWitness p, g w p
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ←Nat.card_eq_fintype_card, overlapWickWitness_card, mul_comm]

private theorem selected_pattern_mass_le {T d m s S : ℕ} (δ : ℕ → ℝ) (f : DerivationTree →₀ ℝ)
    (hs : ∀ t ∈ f.support, t.cost ≤ S) (hs₂ : 2 ≤ s) (hJ : s < levels (1/4) d) :
    (∑ w : Fin (4*((s-2+1)+2)) → f.support, ∑ p : TraceOverlapPattern (Shapes (fun i => (w i).val)),
      if quarterIncidenceHorizonFits δ T d s p ∧
          recoveredPatternSector (fun i => (w i).val) (fun _ => false) (alternatingFlip 2) p ∧ HasPairedDegrees p then
        |∏ i, f (w i).val| * actualWickLabelFactor (fun i => (w i).val) d m p * (2:ℝ)^doubleDegreeCells p
      else 0) ≤ neighborSparseVolumeFourth 2 14 d m (s-2+1) (suffixVolumeCap (1/4) d S) f := by
  let N := suffixVolumeCap (1/4) d S
  let g := fun (w : Fin (4*((s-2+1)+2)) → f.support) (p : TraceOverlapPattern (Shapes (fun i => (w i).val))) =>
    if quarterIncidenceHorizonFits δ T d s p ∧
        recoveredPatternSector (fun i => (w i).val) (fun _ => false) (alternatingFlip 2) p ∧ HasPairedDegrees p then
      |∏ i, f (w i).val| * actualWickLabelFactor (fun i => (w i).val) d m p else 0
  apply le_trans (le_of_eq (b:=∑ w, ∑ p, g w p*(overlapContractionCount p:ℝ)) ?_) ?_
  · apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [g]
    split_ifs with h
    · rw [paired_degree_contraction_count h.2.1 h.2.2]
      push_cast
      rfl
    · simp
  · rw [sum_patterns_as_witnesses]
    unfold neighborSparseVolumeFourth
    apply le_trans _ (Finset.single_le_sum (f:=fun C : Fin 4 → Bool =>
      ∑ X : SupportedOriginalWickInput f (4*((s-2+1)+2)), if everyGroupVolume N (alternatingFlip 2) X.trees ∧
        (dimensionDeficit X.trees X.pattern).toNat = 2 ∧ tailNeighborExponent X.pattern (alternatingFlip 2) ≤ 14
        then |collisionFourthTerm d m C X| else 0) (fun C _ => Finset.sum_nonneg fun X _ => by
          split_ifs <;> positivity) (Finset.mem_univ (fun _ => false)))
    apply Finset.sum_le_sum
    intro X _
    dsimp only [g]
    split_ifs with h h' h'
    · rw [collisionFourthTerm_uncentered,ite_eq_left h.2.1,abs_mul,abs_of_nonneg (actualWickLabelFactor_nonneg ..)]
    · have hz₀ : (dimensionDeficit X.trees X.pattern).toNat = 2 := h.1.1.1
      have hz : dimensionDeficit X.trees X.pattern = 2 := by omega
      exact (h' ⟨everySuffixFits_volume hs (by omega : s-2+2 < levels (1/4) d) _ X.1 h.1.1.2.1.1,
        hz₀,uncentered_tailNeighborExponent_le (z:=2) h.2.1 X.witness hz⟩).elim
    · exact abs_nonneg _
    · rfl

/-- The sum of the magnitudes of all retained word contributions. Each pattern
weight within a word is nonnegative. -/
noncomputable def quarterAbsoluteWordSum (δ : ℕ → ℝ) (T d m s : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ w : Fin (4*((s-2+1)+2)) → f.support,
    |(∏ i, f (w i).val) * quarterWordPatternMass δ T d m s (fun i => (w i).val)|

/-- Four tail boundary pins and the nonfresh head contacts bound even the
sum of absolute word contributions by the fourteen-incidence stratum. -/
private theorem quarter_absolute_word_sum_le_neighbor {T d m s S : ℕ}
    (δ : ℕ → ℝ) (f : DerivationTree →₀ ℝ) (hs : ∀ t ∈ f.support, t.cost ≤ S)
    (hs₂ : 2 ≤ s) (hJ : s < levels (1/4) d) :
    quarterAbsoluteWordSum δ T d m s f ≤
      neighborSparseVolumeFourth 2 14 d m (s-2+1) (suffixVolumeCap (1/4) d S) f := by
  apply le_trans _ (selected_pattern_mass_le (T:=T) (m:=m) δ f hs hs₂ hJ)
  apply Finset.sum_le_sum
  intro w _
  rw [abs_mul,abs_of_nonneg (quarterWordPatternMass_nonneg δ T d m s _),quarterWordPatternMass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  split_ifs <;> simp [mul_assoc]

/-- The sum of absolute word contributions decays with every exponent strictly
below five twelfths, uniformly in locations and cutoffs. -/
theorem calibrated_quarter_absolute_word_sum_le {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    {ν : ℝ} (hν : ν < 5/12) :
    let S := (witness (ε:=1/4) (by norm_num) (by norm_num)).size
    let f := retainedWith (1/4) c S
    ∀ᶠ d : ℕ in atTop, ∀ (δ : ℕ → ℝ) (T s : ℕ), 2 ≤ s → s < levels (1/4) d →
      quarterAbsoluteWordSum δ T d (m d) s (f d) ≤ (d:ℝ)^(-ν) := by
  intro S f
  let a := 1/12 + min ((5/12-ν)/20) (1/12)
  have ha : exponent (1/4) < a := by
    have ht := lt_min (by linarith : 0 < (5/12-ν)/20) (by norm_num : (0:ℝ) < 1/12)
    dsimp [a,exponent]
    linarith
  have ha' : a < 1 := by dsimp [a]; linarith [min_le_right ((5/12-ν)/20) (1/12)]
  have he := calibrated_neighbor_sparse_volume_fourth_at_scale (z:=2) (k:=14) (by decide) (by decide)
    (by norm_num) (by norm_num) fam (p:=ν/4) ha ha' (by dsimp [a]; norm_num; linarith [min_le_left ((5/12-ν)/20) (1/12)])
  filter_upwards [he,calibrated_profile_inputs (by norm_num) (by norm_num) fam] with d he hin δ T s hs₂ hJ
  apply (quarter_absolute_word_sum_le_neighbor (T:=T) (S:=S d) δ (f d) hin.2.2.2.2.1 hs₂ hJ).trans
  convert he (s-2+1) using 2; ring

/-- The original signed word sum has the same decay at every location. -/
theorem calibrated_quarter_pattern_sum_le {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    {ν : ℝ} (hν : ν < 5/12) :
    let S := (witness (ε:=1/4) (by norm_num) (by norm_num)).size
    let f := retainedWith (1/4) c S
    ∀ᶠ d : ℕ in atTop, ∀ (δ : ℕ → ℝ) (T s : ℕ), 2 ≤ s → s < levels (1/4) d →
      |quarterPatternSum δ T d (m d) s (f d)| ≤ (d:ℝ)^(-ν) := by
  intro S f
  filter_upwards [calibrated_quarter_absolute_word_sum_le fam hν] with d hd δ T s hs hJ
  exact (Finset.abs_sum_le_sum_abs ..).trans (hd δ T s hs hJ)

open private escape_length_decay from roadmap.critical_escape_minimum_stratum

/-- The absolute fourth roots of the original signed sums tend to zero after
summation over every location. Cutoffs may even vary with the location. -/
theorem calibrated_quarter_pattern_sum_summable {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    (δ : ℕ → ℕ → ℕ → ℝ) (T : ℕ → ℕ → ℕ) :
    let S := (witness (ε:=1/4) (by norm_num) (by norm_num)).size
    let f := retainedWith (1/4) c S
    Tendsto (fun d : ℕ => ∑ s ∈ Finset.Ico 2 (levels (1/4) d),
      |quarterPatternSum (δ d s) (T d s) d (m d) s (f d)|^((1:ℝ)/4)) atTop (𝓝 0) := by
  intro S f
  apply squeeze_zero' (.of_forall fun d => Finset.sum_nonneg fun s _ => Real.rpow_nonneg (abs_nonneg _) _) _
    (escape_length_decay (ε:=1/4) (p:=3/32) (by norm_num) (by norm_num) (by norm_num [exponent]))
  filter_upwards [calibrated_quarter_pattern_sum_le fam (ν:=3/8) (by norm_num)] with d he
  apply Finset.sum_le_sum
  intro s hs
  have hw := he (δ d s) (T d s) s (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2
  exact (Real.rpow_le_rpow (abs_nonneg _) hw (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq (by
    rw [←Real.rpow_mul (Nat.cast_nonneg d)]; norm_num)

/-- After pricing the four tail boundaries and the nonfresh head contacts,
the prospective high-incidence residual has no contributing patterns. -/
theorem quarterNeighborWordMass_eq_zero (δ₀ δ : ℕ → ℝ) (T d m s : ℕ)
    (ts : Fin (4*((s-2+1)+2)) → DerivationTree) : quarterNeighborWordMass δ₀ δ T d m s ts = 0 := by
  unfold quarterNeighborWordMass
  apply Finset.sum_eq_zero
  intro p _
  apply ite_eq_right
  rintro ⟨h,H,hP⟩
  have hcount := paired_degree_contraction_count H hP
  have hcard : 0 < Nat.card (OverlapWickWitness p) := by
    rw [overlapWickWitness_card,hcount]
    positivity
  obtain ⟨W⟩ := (Nat.card_pos_iff.mp hcard).1
  have hz₀ : (dimensionDeficit ts p).toNat = 2 := h.1.1.1
  have hz : dimensionDeficit ts p = 2 := by omega
  have ht := uncentered_tailNeighborExponent_le (z:=2) H W hz
  have hk := (Finset.mem_Icc.mp h.2.1).1
  have hl : bestTailExponent p ≤ tailNeighborExponent p (alternatingFlip 2) := min_le_right ..
  omega

/-- The quarter-schedule horizontal escape estimate holds on both calibrated samples. -/
theorem calibrated_quarter_random_escape {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c) :
    RandomEscapeGood (1/4) m c (witness (ε:=1/4) (by norm_num) (by norm_num)).size := by
  apply calibrated_quarter_escape_of_pattern_sum (α:=0) (β:=0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => 0) (fun k hk => ⟨le_rfl,by
      have hu : k ≤ 22 := (Finset.mem_Icc.mp hk).2
      exact_mod_cast (show 96*0+k<24 by omega)⟩) fam (fun d _ => (d:ℝ)^(-(3/32:ℝ)))
  · filter_upwards [calibrated_quarter_pattern_sum_le fam (ν:=3/8) (by norm_num)] with d he s hs
    obtain ⟨hs₂,hsJ⟩ := Finset.mem_Ico.mp hs
    refine ⟨by positivity,(le_abs_self _).trans ((he _ _ s ((le_max_left ..).trans hs₂) hsJ).trans_eq ?_)⟩
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg d)]
    norm_num
  · simpa using escape_length_decay (ε:=1/4) (p:=3/32) (by norm_num) (by norm_num) (by norm_num [exponent])

/-- The error estimate uses the absolute mass of the original accepted diagrams.
It holds for all cutoffs and retains the signs of the two complete sums. -/
theorem quarter_pattern_aspect_error {T d m s S : ℕ} (hd : 0 < d) (hm : d ≤ m)
    (δ : ℕ → ℝ) (f : DerivationTree →₀ ℝ) (hs : ∀ t ∈ f.support, t.cost ≤ S)
    (hs₂ : 2 ≤ s) (hJ : s < levels (1/4) d) {η : ℝ}
    (hη : 128*(suffixVolumeCap (1/4) d S:ℝ)^2 / d ≤ η) (hsmall : η ≤ 1/2) :
    |quarterPatternSum δ T d m s f - quarterAspectSum δ T d m s f| ≤
      2*η * neighborSparseVolumeFourth 2 14 d m (s-2+1) (suffixVolumeCap (1/4) d S) f := by
  have hη₀ : 0 ≤ η := le_trans (by positivity) hη
  apply le_trans _ (mul_le_mul_of_nonneg_left (selected_pattern_mass_le (T:=T) (m:=m) δ f hs hs₂ hJ) (by positivity : 0 ≤ 2*η))
  unfold quarterPatternSum quarterWordPatternMass quarterAspectSum
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun p _ => ?_)
  split_ifs with h
  · have hv := everySuffixFits_volume hs (by omega : s-2+2 < levels (1/4) d) _ w h.1.1.2.1.1
    have hz := h.1.1.1
    have he := finite_weight_error hd hm (p:=p) hv (by omega) hη hsmall
    rw [show (∏ i, f (w i).val) * (actualWickLabelFactor _ d m p * 2 ^ doubleDegreeCells p) -
          (∏ i, f (w i).val) * quarterAspectWeight p d m * 2 ^ doubleDegreeCells p =
        (∏ i, f (w i).val) * (actualWickLabelFactor _ d m p - quarterAspectWeight p d m) * 2 ^ doubleDegreeCells p by ring,
      abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^doubleDegreeCells p)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (abs_nonneg _)) (by positivity)).trans_eq (by ring)
  · simp

/-- Uniformly through all late locations, the signed finite-label correction
decays with every exponent strictly below five fourths. -/
theorem calibrated_quarter_pattern_aspect_error {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    {ν : ℝ} (hν : ν < 5/4) :
    let S := (witness (ε:=1/4) (by norm_num) (by norm_num)).size
    let f := retainedWith (1/4) c S
    ∀ᶠ d : ℕ in atTop, ∀ (δ : ℕ → ℝ) (T s : ℕ), 2 ≤ s → s < levels (1/4) d →
      |quarterPatternSum δ T d (m d) s (f d) - quarterAspectSum δ T d (m d) s (f d)| ≤ (d:ℝ)^(-ν) := by
  intro S f
  let N := fun d => suffixVolumeCap (1/4) d (S d)
  let t := min ((5/4 - ν)/32) (1/400)
  let a := 1/12+t
  let p := 5/48-3*t
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht₁ : t ≤ (5/4-ν)/32 := min_le_left ..
  have ht₂ : t ≤ 1/400 := min_le_right ..
  have ha : exponent (1/4) < a := by norm_num [a,exponent]; linarith
  have ha' : a < 1 := by dsimp [a]; linarith
  have hN := calibrated_suffix_volume_le_rpow (by norm_num : (0:ℝ)<1/4) (by norm_num) ha
  have habs := calibrated_neighbor_sparse_volume_fourth_at_scale (z:=2) (k:=14)
    (by decide) (by decide) (by norm_num) (by norm_num) fam (p:=p) ha ha' (by dsimp [a,p]; linarith)
  have hC := ((tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (256:ℝ)
  have hneg : 0 < 1-2*a := by dsimp [a]; linarith
  have hsmall := ((tendsto_rpow_atTop hneg).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (256:ℝ)
  filter_upwards [calibrated_profile_inputs (by norm_num) (by norm_num) fam,hN,habs,hC,hsmall] with d hin hN habs hC hsmall
  obtain ⟨hd,_,hm,_,hs,_⟩ := hin
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have hd₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  change (N d:ℝ) ≤ (d:ℝ)^a at hN
  change (256:ℝ) ≤ (d:ℝ)^t at hC
  change (256:ℝ) ≤ (d:ℝ)^(1-2*a) at hsmall
  let η := 128*(d:ℝ)^(2*a-1)
  have hη : 128*(N d:ℝ)^2 / d ≤ η := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN 2) (by norm_num : (0:ℝ)≤128)) hd₀.le).trans_eq
    dsimp [η]
    rw [← Real.rpow_mul_natCast hd₀.le, Real.rpow_sub hd₀, Real.rpow_one]
    push_cast
    rw [mul_comm a 2]
    ring
  have hhalf : η ≤ 1/2 := by
    dsimp [η]
    rw [show 2*a-1 = -(1-2*a) by ring, Real.rpow_neg hd₀.le, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hd₀ _)).mpr (by linarith)
  intro δ T s hs₂ hJ
  have he := quarter_pattern_aspect_error (T:=T) (m:=m d) (S:=S d) hd hm δ (f d) hs hs₂ hJ hη hhalf
  apply he.trans
  apply (mul_le_mul_of_nonneg_left (habs (s-2+1)) (by dsimp [η]; positivity : 0 ≤ 2*η)).trans
  calc
    2*η*(d:ℝ)^(-4*p) = 256*((d:ℝ)^(2*a-1)*(d:ℝ)^(-4*p)) := by dsimp [η]; ring
    _ ≤ (d:ℝ)^t*((d:ℝ)^(2*a-1)*(d:ℝ)^(-4*p)) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (d:ℝ)^(t+(2*a-1+-4*p)) := by rw [←Real.rpow_add hd₀,←Real.rpow_add hd₀]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd₁ (by dsimp [a,p]; linarith)

/-- Even with cutoffs varying with the location, the sum of absolute fourth
roots of the finite-label correction tends to zero on the full horizon. -/
theorem calibrated_quarter_pattern_aspect_error_summable {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1/2) m c)
    (δ : ℕ → ℕ → ℕ → ℝ) (T : ℕ → ℕ → ℕ) :
    let S := (witness (ε:=1/4) (by norm_num) (by norm_num)).size
    let f := retainedWith (1/4) c S
    Tendsto (fun d : ℕ => ∑ s ∈ Finset.Ico 2 (levels (1/4) d),
      |quarterPatternSum (δ d s) (T d s) d (m d) s (f d) -
        quarterAspectSum (δ d s) (T d s) d (m d) s (f d)|^((1:ℝ)/4)) atTop (𝓝 0) := by
  intro S f
  apply squeeze_zero' (.of_forall fun d => Finset.sum_nonneg fun s _ => Real.rpow_nonneg (abs_nonneg _) _) _
    (escape_length_decay (ε:=1/4) (p:=1/8) (by norm_num) (by norm_num) (by norm_num [exponent]))
  filter_upwards [calibrated_quarter_pattern_aspect_error fam (ν:=1/2) (by norm_num)] with d he
  apply Finset.sum_le_sum
  intro s hs
  have hw := he (δ d s) (T d s) s (Finset.mem_Ico.mp hs).1 (Finset.mem_Ico.mp hs).2
  exact (Real.rpow_le_rpow (abs_nonneg _) hw (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq (by
    rw [←Real.rpow_mul (Nat.cast_nonneg d)]; norm_num)

end EllipsoidFitting.Roadmap.ProfileEscape
