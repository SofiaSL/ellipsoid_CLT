import graph.gaussian.chaos_fourth_moment
import roadmap.critical_nonback
import roadmap.critical_nonback_cost_contact
import roadmap.critical_nonback_geometry_deep
import roadmap.critical_nonback_geometry_orbits
import roadmap.critical_nonback_cell_lift
import graph.gaussian.fixed_chaos_fourth

/-!
# Critical glue index

This module collects the following parts, each in its own section:

- `critical_nonback_geometry_paid`: Removing all sufficiently repeated, cell-disjoint signed placements
- `critical_nonback_contact_task`: The low-level task after removing the paid contact classes
- `critical_glue_collision_coupling`: Direct coupling from the original low collision to its signed core
- `critical_nonback_residual`: The remaining first-location signed trace
- `critical_nonback_single_cell`: Exact contraction at a shared unit Hermite cell
- `critical_nonback_glue_contraction`: The two signed Hermite fields at a single shared glue cell
- `critical_glue_chaos_moments`: Even moments of signed matrices in one physical Hermite degree
- `critical_glue_index`: The physical Fourier index of a selected glue branch
-/

/-! ## `critical_nonback_geometry_paid` -/

section

/-! # Removing all sufficiently repeated, cell-disjoint signed placements

Each sample row in common pays five units and each extra common circle
pays two. Ten units suffice for the full calibrated operator radius.
The three boundary columns and all Hermite interference are included. -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
  VerticalTailVariance
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private terminalAmplitude_sq first_difference_eq_sector from roadmap.critical_nonback_geometry_deep

/-- The deterministic test on an original ordered pair of labeled trees. -/
def paidContacts {f : DerivationTree →₀ ℝ} {d m : ℕ} (z : PairRecord f d m) : Prop :=
  cellsDisjoint z.2.2 ∧ 10 ≤ 5*rowRepeats z.2.2+2*circleRepeats z.2.2

private theorem finite_paid_sector {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4) (hη : 0<η)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
        (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
        (∀ z,P z → paidContacts z ∧ rowRepeats z.2.2+circleRepeats z.2.2<64) →
        gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/2048 < ‖pairSector f a P v‖} ≤
          ENNReal.ofReal (1/(128*(d:ℝ)^2)) := by
  obtain ⟨C,hC,hprices⟩ := witness_pair_prices hε hu fam
  let B₀ := 32*(2:ℝ)^516*(Real.exp 1)^2*C^64
  let B₁ := 32*(2:ℝ)^32*(Real.exp 1)^2*20000*300000000*C^3
  let B₂ := 32*(2:ℝ)^28*5000^2*300000000^2
  let B₃ := 32*(2:ℝ)^32*9^5*300000000^2*C^3
  let B := max (max B₀ B₁) (max B₂ B₃)
  have hb₀ : B₀≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hb₁ : B₁≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hb₂ : B₂≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hb₃ : B₃≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hB : 0≤ B := (show 0≤ B₀ by dsimp [B₀]; positivity).trans hb₀
  filter_upwards [hprices,tail_of_finite_paid_bins (p:=10) η B hη hB,calibrated_backtrack_inputs hε hu hs fam,
    witness_contact_sample_lower hε hu fam,witness_pair_columns hε hu,witness_cost_square_room hε hu hs fam 2500 (by norm_num)] with
    d hprices htail ⟨hd,hm,hb,_,hv,hM⟩ hsamp hcol hrow f a P ha hp
  let γ := aspect d (m d)
  let S := (witness hε hu).size d
  have hV : orderedMass γ f ≤ 1 := by
    simpa only [orderedMass,f,γ,retainedWith,retained_leadingVariance_eq _ _ _ _ hb] using hv
  have hR : 625*(2*(S:ℝ))^2 ≤ (m d:ℝ) := by
    change 2500*(S:ℝ)^2 ≤ (m d:ℝ) at hrow
    linarith only [hrow]
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hK : (4*(S:ℝ)+1)^2 ≤ d := hcol.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1/2:ℝ)≤1))
  have hsize : ∀ t ∈ f.support,t.cost ≤ S := fun t ht => retained_support_cost _ _ _ _ _ ht
  have hf : ∀ t ∈ f.support,Cactus.Proper t := retained_support_proper _ _ _ _ hb
  apply htail (m d) f a P (fun z h => ⟨(hp z h).2,(hp z h).1.2⟩)
  intro h k hsmall hpay
  let Q (z : PairRecord f d (m d)) := P z ∧ rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k
  have hQ (z) (hz : Q z) : cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k :=
    ⟨(hp z hz.1).1.1,hz.2⟩
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2=γ/2 := by dsimp [γ,aspect]; ring
  have hM0 : 0≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg (fun _ _ => by positivity)
  by_cases hpaid : 12≤5*h+2*k
  · apply (cell_exact_contact_energy_32 hd (hd.trans_le hm) hg hcal f hf hsize hV hR hK a ha Q hQ).trans
    apply (finite_paid_price hd hC (by positivity) (by positivity) hprices.1 hprices.2 hsmall hpaid).trans
    exact div_le_div_of_nonneg_right hb₀ (by positivity)
  · rcases (show (h=1 ∧ k=3) ∨ (h=2 ∧ k=0) ∨ (h=0 ∧ k=5) by
      have : h=0 ∨ h=1 ∨ h=2 := by omega
      rcases this with rfl|rfl|rfl <;> omega) with h₁ | h₂ | h₃
    · obtain ⟨rfl,rfl⟩ := h₁
      apply (cell_one_row_contact_energy hd (hd.trans_le hm) hg hcal f hf hsize hV hR hK a ha Q hQ).trans
      apply (finite_one_three_price hd (hd.trans_le hm) hsamp (zero_le_one.trans hC) hM
        (by positivity) hprices.2).trans
      exact div_le_div_of_nonneg_right hb₁ (by positivity)
    · obtain ⟨rfl,rfl⟩ := h₂
      apply (cell_cost_energy_two_rows hd (hd.trans_le hm) hg hcal f hf a ha Q hQ).trans
      apply (finite_two_row_price hd (hd.trans_le hm) hsamp hM0 hM).trans
      exact div_le_div_of_nonneg_right hb₂ (by positivity)
    · obtain ⟨rfl,rfl⟩ := h₃
      apply (cell_cost_energy_five_columns hd (hd.trans_le hm) hg hcal f hf hsize a ha Q hQ).trans
      apply (finite_five_column_price hd (zero_le_one.trans hC) hprices.2 hM0 hM).trans
      exact div_le_div_of_nonneg_right hb₃ (by positivity)

/-- Any deterministic subset passing the ten-unit test, including
arbitrary mixtures of tree sizes and both signs of the amplitude. -/
theorem calibrated_paid_sector {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4) (hη : 0<η)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
        (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) → (∀ z,P z → paidContacts z) →
        gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/1024 < ‖pairSector f a P v‖} ≤
          ENNReal.ofReal (1/(64*(d:ℝ)^2)) := by
  filter_upwards [finite_paid_sector hε hu hs hη fam,calibrated_fixed_joint_sector hε hu hs fam,
    eventually_ge_atTop (2048:ℕ)] with d hsmall hlarge hd f a P ha hp
  let Q (z : PairRecord f d (m d)) := rowRepeats z.2.2+circleRepeats z.2.2<64
  let A := pairSector f a fun z => P z ∧ Q z
  let B := pairSector f a fun z => P z ∧ ¬Q z
  let R := (d:ℝ)^(-(1/2:ℝ)+η)
  have hd2 : (2048:ℝ)≤ d := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤ d := by linarith
  have hd0 := zero_lt_one.trans_le hd1
  have hA := hsmall a (fun z => P z ∧ Q z) ha (fun z hz => ⟨hp z hz.1,hz.2⟩)
  have hB := hlarge a (fun z => P z ∧ ¬Q z) ha (fun z hz => ⟨(hp z hz.1).1,le_of_not_gt hz.2⟩)
  have h3 : 1/(d:ℝ)^3 ≤ R/2048 := by
    have h : (d:ℝ)⁻¹ ≤ R := by
      simpa only [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le hd1
        (show (-1:ℝ)≤ -(1/2:ℝ)+η by linarith only [hη])
    apply (show 1/(d:ℝ)^3 ≤ (d:ℝ)⁻¹/2048 from ?_).trans (div_le_div_of_nonneg_right h (by norm_num))
    rw [inv_eq_one_div,div_div,one_div_le_one_div (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hd2 hd0.le,pow_le_pow_right₀ hd1 (show 2≤3 by omega)]
  have h9 : 1/(d:ℝ)^9 ≤ 1/(128*(d:ℝ)^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have h128 : (128:ℝ) ≤ d := by linarith
    calc 128*(d:ℝ)^2 ≤ (d:ℝ)^3 := by nlinarith only [mul_le_mul_of_nonneg_right h128 (sq_nonneg (d:ℝ))]
         _ ≤ _ := pow_le_pow_right₀ hd1 (by omega)
  have hsub : {v | R/1024 < ‖pairSector f a P v‖} ⊆ {v | R/2048 < ‖A v‖} ∪ {v | 1/(d:ℝ)^3 < ‖B v‖} := by
    intro v hv
    by_contra h
    have hn : ¬(R/2048 < ‖A v‖ ∨ 1/(d:ℝ)^3 < ‖B v‖) := h
    have hnorm := (norm_add_le (A v) (B v)).trans (add_le_add (le_of_not_gt (not_or.mp hn).1)
      ((le_of_not_gt (not_or.mp hn).2).trans h3))
    change R/1024 < ‖pairSector f a P v‖ at hv
    rw [pairSector_partition f a P Q v] at hv
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge (hnorm.trans_eq (by ring))
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hA hB).trans ?_))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc 1/(128*(d:ℝ)^2)+1/(d:ℝ)^9 ≤ 1/(128*(d:ℝ)^2)+1/(128*(d:ℝ)^2) := add_le_add le_rfl h9
       _ = _ := by ring

/-- The actual remaining signed first collision on the original Gaussian sample. -/
noncomputable def remainingPaidContacts {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  pairSector f (terminalAmplitude (d:=d) ε f) (fun z => terminalNonback z ∧ ¬paidContacts z) v

theorem first_sub_remainingPaidContacts {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    nonbacktrackingDifference ε f v-remainingPaidContacts ε f v =
      pairSector f (terminalAmplitude (d:=d) ε f) (fun z => terminalNonback z ∧ paidContacts z) v := by
  rw [first_difference_eq_sector,pairSector_partition f _ terminalNonback paidContacts v,remainingPaidContacts,add_sub_cancel_right]

/-- With inverse-square failure probability, deleting all the paid labels
at once costs at most a 1/1024 fraction of the critical operator radius. -/
theorem calibrated_first_paid_contacts {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4) (hη : 0<η)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/1024 <
        ‖nonbacktrackingDifference ε f v-remainingPaidContacts ε f v‖} ≤ ENNReal.ofReal (1/(64*(d:ℝ)^2)) := by
  filter_upwards [calibrated_paid_sector hε hu hs hη fam] with d h f
  simp_rw [first_sub_remainingPaidContacts]
  exact h _ _ (terminalAmplitude_sq ε f) (fun _ hz => hz.2)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_contact_task` -/

section

/-! # The low-level task after removing the paid contact classes

The first-location input is a signed matrix on shared Hermite cells and
the small list of unremoved row and circle repeat counts. The same residual
at later locations enters the original low-level tail implication. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof FirstFluctuation

/-- The complete list of remaining repeat counts among pairs with disjoint
Gaussian cells. The two zero counts together would give a fresh join. -/
theorem contact_core_disjoint_counts {f : DerivationTree →₀ ℝ} {d m : ℕ} (z : PairRecord f d m)
    (hn : terminalNonback z) (hd : cellsDisjoint z.2.2)
    (h : ¬paidContacts z) :
    (rowRepeats z.2.2=0 ∧ circleRepeats z.2.2∈Finset.Icc 1 4) ∨
    (rowRepeats z.2.2=1 ∧ circleRepeats z.2.2≤2) := by
  have hp : ¬10≤5*rowRepeats z.2.2+2*circleRepeats z.2.2 := fun hx => h ⟨hd,hx⟩
  have hnf : ¬(rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=0) := fun hz => hn.1 (fresh_of_no_repeats z hz.1 hz.2)
  rw [Finset.mem_Icc]
  by_cases hr : rowRepeats z.2.2=0 <;> omega

/-- On both calibrated samples, an operator estimate on the explicit
contact remainder and the later signed matrices gives the complete low-level task. -/
theorem lowLevelTail_of_contact_core_and_later {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hcore : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/1024 < ‖remainingPaidContacts ε f v‖} ≤
        ENNReal.ofReal (1/(64*(d:ℝ)^2)))
    (hlater : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ s ∈ Finset.Icc 2 (2*(12*degree ε d+2)), gaussianSample d (m d)
        {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 < ‖frequencyNonfreshDifference ε f s v‖} ≤
          ENNReal.ofReal (1/(16*(d:ℝ)^2))) :
    LowLevelTail ε m b (witness hε hu).size := by
  apply lowLevelTail_of_lowResidual hε hu hs fam
  filter_upwards [calibrated_first_paid_contacts hε hu hs (show 0<ε/8 by positivity) fam,hcore,hlater,
    eventually_ge_atTop (1:ℕ)] with d hdiff hfirst hl hd s hloc
  let f := retainedWith ε b (witness hε hu).size d
  by_cases h : s=1
  · subst s
    let r := (d:ℝ)^(-(1/2:ℝ)+ε/8)
    let N := @nonbacktrackingDifference d (m d) ε f
    let A := @remainingPaidContacts d (m d) ε f
    have hr : 0≤ r := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hsub : {v | r/256 < ‖N v‖} ⊆ {v | r/1024 < ‖N v-A v‖} ∪ {v | r/1024 < ‖A v‖} := by
      intro v hv
      by_contra hh
      have hh' : ¬(r/1024<‖N v-A v‖ ∨ r/1024<‖A v‖) := hh
      have hn := (norm_add_le (N v-A v) (A v)).trans
        (add_le_add (le_of_not_gt (not_or.mp hh').1) (le_of_not_gt (not_or.mp hh').2))
      rw [sub_add_cancel] at hn
      try simp only [Set.mem_ofPred_eq] at hv
      exact hv.not_ge (hn.trans (by linarith only [hr]))
    simp only [lowResidual,ite_true]
    apply (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hdiff hfirst).trans ?_))
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hx : (0:ℝ)< d := by exact_mod_cast hd
    have hy : 0≤1/(64*(d:ℝ)^2) := by positivity
    linarith only [hy,show 1/(16*(d:ℝ)^2)=4*(1/(64*(d:ℝ)^2)) by ring]
  · have hh := Finset.mem_Icc.mp hloc
    simpa only [lowResidual,ite_eq_right h] using hl s (Finset.mem_Icc.mpr ⟨by omega,hh.2⟩)

end EllipsoidFitting.Roadmap.HorizontalTasks

end

/-! ## `critical_glue_collision_coupling` -/

section

/-! # Direct coupling from the original low collision to its signed core

On the first location the core is the remaining paid-contact matrix, and
on each later location it is the frequency-restricted nonfresh difference.
The difference from the original semicircle collision has inverse-square
failure probability at a fraction of the witness operator radius. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ENNReal
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open EllipsoidFitting.Graph Quantitative ProperRecursion HorizontalJoin ShortTrees OriginalEstimatesProof
  FirstFluctuation ShortCollision
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

noncomputable def collisionCore {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  if s=1 then remainingPaidContacts ε f v else frequencyNonfreshDifference ε f s v

private abbrev step {Ω : Type} [MeasurableSpace Ω] {d : ℕ} (μ : Measure Ω) (A B : Ω → Mat d) (r p : ℝ) :=
  μ {v | r<‖A v-B v‖}≤ ENNReal.ofReal p

private theorem join_step {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω} {A B C : Ω → Mat d}
    {r s p t : ℝ} (h : step μ A B r p) (k : step μ B C s t) (hp : 0≤ p) (ht : 0≤ t) :
    step μ A C (r+s) (p+t) := by
  apply (measure_mono (t:={v | r<‖A v-B v‖}∪{v | s<‖B v-C v‖}) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add h k).trans_eq (ENNReal.ofReal_add hp ht).symm))
  intro v hv
  by_contra hn
  have hn' : ¬(r<‖A v-B v‖ ∨ s<‖B v-C v‖) := hn
  try simp only [Set.mem_ofPred_eq] at hv
  exact hv.not_ge ((norm_sub_le_norm_sub_add_norm_sub _ (B v) _).trans
    (add_le_add (le_of_not_gt (not_or.mp hn').1) (le_of_not_gt (not_or.mp hn').2)))

theorem calibrated_collision_core_error {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀s∈Finset.Ico 1 d,gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/32<
        ‖semicircleCollision f s v-collisionCore ε f s v‖} ≤ ENNReal.ofReal (1/(4*(d:ℝ)^2)) := by
  have hη : 0<ε/16 := by positivity
  have hsl := ((tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 16
  filter_upwards [calibrated_tree_replacement hε hu hs fam,calibrated_polynomial_levels hε hu hs hη (by linarith) 3 fam,
    calibrated_matched_remainder hε hu hs fam,calibrated_first_remainder_mean_fits_fixed hε hu hs fam 256 (by norm_num),
    calibrated_low_residual_error hε hu hs fam,calibrated_first_paid_contacts hε hu hs (show 0<ε/8 by positivity) fam,
    calibrated_backtrack_inputs hε hu hs fam,hsl,eventually_ge_atTop (2048:ℕ)]
    with d hcap hshort hmatch hmean hres hpay ⟨hd,hdm,_⟩ hlarge hdlarge f s hloc
  let μ := gaussianSample d (m d)
  let cap := fun v => shortCollision (d:=d) (m:=m d) f (cappedTree ε d) s v
  let rem := fun v : Fin (m d) → Fin d → ℝ => remainingLowCollision ε f s v
  let mat := fun v : Fin (m d) → Fin d → ℝ => matchedRemainder ε f s v
  let cen := fun v : Fin (m d) → Fin d → ℝ => centeredMatchedRemainder ε f s v
  let res := fun v : Fin (m d) → Fin d → ℝ => lowResidual ε f s v
  let R := (d:ℝ)^(-(1/2:ℝ)+ε/8)
  let r := R/256
  let p := 1/(64*(d:ℝ)^2)
  have hd2048 : (2048:ℝ)≤ d := by exact_mod_cast hdlarge
  have hd1 : (1:ℝ)≤ d := by linarith
  have hd0 := zero_lt_one.trans_le hd1
  have hR : 0< R := Real.rpow_pos_of_pos hd0 _
  have hr : 0< r := by dsimp [r]; positivity
  have hp : 0≤ p := by dsimp [p]; positivity
  have hrad (n : ℕ) (hn : 2≤ n) : 5/(d:ℝ)^n≤ r := by
    have hscale : (d:ℝ)⁻¹≤ R := by
      rw [←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
    apply le_trans _ (div_le_div_of_nonneg_right hscale (by norm_num : (0:ℝ)≤256))
    rw [←one_div,div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H := pow_le_pow_right₀ hd1 hn
    nlinarith only [H,mul_le_mul_of_nonneg_right hd2048 hd0.le,hd0]
  have hbudget (c : ℝ) (hc : 0≤ c) (hc' : c≤22) (n : ℕ) (hn : 3≤ n) : c/(d:ℝ)^n≤ p := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H := pow_le_pow_right₀ hd1 hn
    have H' : c*64≤ d := by linarith only [hc',hd2048]
    nlinarith only [H,mul_le_mul_of_nonneg_right H' (sq_nonneg (d:ℝ))]
  have h₁ : step μ (semicircleCollision f s) cap r p := by
    apply (measure_mono _).trans (hcap.trans (ENNReal.ofReal_le_ofReal (hbudget 22 (by norm_num) le_rfl 17 (by decide))))
    intro v hv
    exact ⟨s,hloc,(hrad 16 (by decide)).trans_lt hv⟩
  have h₂ : step μ cap rem r p := by
    have hn : 0< s := (Finset.mem_Ico.mp hloc).1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hsize : (d:ℝ)^(-(1/2:ℝ)+ε/16)/16≤ r := by
      dsimp only [r,R]
      rw [show -(1/2:ℝ)+ε/8=(-(1/2:ℝ)+ε/16)+ε/16 by ring,Real.rpow_add hd0 (-(1/2:ℝ)+ε/16) (ε/16)]
      have H : 16≤(d:ℝ)^(ε/16) := hlarge
      nlinarith only [mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hd0.le (-(1/2:ℝ)+ε/16))]
    apply (measure_mono _).trans (hshort.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro v hv
      change r<‖cap v-rem v‖ at hv
      simp only [cap,rem,remainingLowCollision,sub_sub_cancel] at hv
      split_ifs at hv with hh
      · exact ⟨k,by push_cast at hh;linarith only [hh],hsize.trans_lt hv⟩
      · exact False.elim (hr.not_gt (by simpa using hv))
    · simpa only [Real.rpow_neg hd0.le,Real.rpow_natCast,one_div] using hbudget 1 (by norm_num) (by norm_num) 3 (by decide)
  have h₃ : step μ rem mat r p := by
    apply (measure_mono _).trans (hmatch.trans (ENNReal.ofReal_le_ofReal (hbudget 10 (by norm_num) (by norm_num) 15 (by decide))))
    intro v hv
    exact ⟨s,hloc,(hrad 12 (by decide)).trans_lt hv⟩
  have h₄ : step μ mat cen r p := by
    have hnorm (v) : ‖mat v-cen v‖≤ r := by
      dsimp only [mat,cen,centeredMatchedRemainder]
      rw [sub_sub_cancel,matched_mean_eq_first_bias hε hu b hd (hd.trans_le hdm) (Finset.mem_Ico.mp hloc).1]
      split_ifs
      · exact hmean
      · simpa using hr.le
    have hempty : {v | r<‖mat v-cen v‖}=∅ := by ext v; exact iff_false_intro (hnorm v).not_gt
    unfold step
    rw [hempty,measure_empty]
    exact bot_le
  have h₅ : step μ cen res r (4*p) := by
    apply (hres s hloc).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    dsimp only [p];ring
  have h₆ : step μ res (collisionCore ε f s) r p := by
    by_cases hs' : s=1
    · subst s
      apply (measure_mono _).trans hpay
      intro v hv
      simp only [Set.mem_ofPred_eq]
      apply (show R/1024≤ r by dsimp only [r];linarith only [hR]).trans_lt
      simpa only [Set.mem_ofPred_eq,lowResidual,res,collisionCore,ite_true] using hv
    · have H (v) : res v=collisionCore ε f s v := by simp [res,lowResidual,collisionCore,hs']
      unfold step
      simp only [H,sub_self,norm_zero,not_lt.mpr hr.le,Set.ofPred_false,measure_empty,zero_le]
  have H := join_step (join_step (join_step (join_step (join_step h₁ h₂ hp hp) h₃ (by positivity) hp)
    h₄ (by positivity) hp) h₅ (by positivity) (by positivity)) h₆ (by positivity) hp
  apply (measure_mono ?_).trans (H.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro v hv
    change r+r+r+r+r+r<‖semicircleCollision f s v-collisionCore ε f s v‖
    change R/32<‖semicircleCollision f s v-collisionCore ε f s v‖ at hv
    apply lt_of_le_of_lt _ hv
    dsimp only [r]
    linarith only [hR]
  · dsimp only [p]
    have H0 : 0≤((d:ℝ)^2)⁻¹ := by positivity
    ring_nf at H0 ⊢
    linarith

/-- Only one copy of the first-location exception enters the threshold
assembly, so it is enough that the probability of its failure tends to zero. -/
theorem calibrated_first_collision_core_good {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖semicircleCollision f 1 v-remainingPaidContacts ε f v‖≤(d:ℝ)^(-(1/2:ℝ)+ε/8)/32) := by
  have hlim : Tendsto (fun d : ℕ => 1/(4*(d:ℝ)^2)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    have H := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_apply,Real.rpow_two] using H.const_mul_atTop (by norm_num : (0:ℝ)<4)
  have he := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (Eventually.of_forall fun _ => zero_le)
  filter_upwards [calibrated_collision_core_error hε hu hs fam,eventually_ge_atTop (2:ℕ)] with d h hd
  simpa only [not_le,collisionCore,ite_true] using h 1 (Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩)

/-- The inverse-square marginal estimate at each later location survives the
coupling to the original matrix with the standard low-level budget. -/
theorem calibrated_later_collision_of_frequency_tail {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hlater : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ s ∈ Finset.Icc 2 (2*(12*degree ε d+2)), gaussianSample d (m d)
        {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 < ‖frequencyNonfreshDifference ε f s v‖} ≤
          ENNReal.ofReal (1/(16*(d:ℝ)^2))) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ s ∈ Finset.Icc 2 (2*(12*degree ε d+2)), gaussianSample d (m d)
        {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/8 < ‖semicircleCollision f s v‖} ≤
          ENNReal.ofReal (1/(d:ℝ)^2) := by
  filter_upwards [hlater,calibrated_collision_core_error hε hu hs fam,low_horizon_lt_dimension hε hu]
    with d hl hc hD f s hloc
  let X := semicircleCollision (d:=d) (m:=m d) f s
  let Y := frequencyNonfreshDifference (d:=d) (m:=m d) ε f s
  let R := (d:ℝ)^(-(1/2:ℝ)+ε/8)
  obtain ⟨hs',hS⟩ := Finset.mem_Icc.mp hloc
  have hC := hc s (Finset.mem_Ico.mpr ⟨by omega,hS.trans_lt hD⟩)
  simp only [collisionCore,ite_eq_right (by omega : s≠1)] at hC
  have hL := hl s hloc
  apply (measure_mono (t:={v | R/32<‖X v-Y v‖}∪{v | R/256<‖Y v‖}) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add hC hL).trans ?_))
  · intro v hv
    by_contra h
    have hn : ¬(R/32<‖X v-Y v‖ ∨ R/256<‖Y v‖) := h
    have hh := (norm_add_le (X v-Y v) (Y v)).trans
      (add_le_add (le_of_not_gt (not_or.mp hn).1) (le_of_not_gt (not_or.mp hn).2))
    rw [sub_add_cancel] at hh
    change R/8<‖X v‖ at hv
    linarith only [hh,hv,Real.rpow_nonneg (Nat.cast_nonneg d) (-(1/2:ℝ)+ε/8)]
  · rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h0 : 0≤((d:ℝ)^2)⁻¹ := by positivity
    ring_nf at h0 ⊢
    linarith

end EllipsoidFitting.Roadmap.HorizontalTasks

end

/-! ## `critical_nonback_residual` -/

section

/-! # The remaining first-location signed trace

The exact first-location trace can be restricted to diagrams outside two
controlled families. The estimate on the complementary finite sum uses
only the required scalar upper tail of the trace moment. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical HorizontalTasks
  FirstFluctuation

/-- The large-excess diagrams to remove from the first signed trace. -/
noncomputable def firstLinearDiagrams (f : DerivationTree →₀ ℝ) (q : ℕ) :
    Finset (SupportedOriginalWickInput f (2*q*(0+2))) := Finset.univ.filter (linearExcess q)

theorem calibrated_first_linear_excess {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) {q : ℕ} (hq : 0< q)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      (∑ X ∈ firstLinearDiagrams f q, |firstNonbackTerm ε d (m d) X|) ≤ 4*(d:ℝ)^(1-(q:ℝ)) := by
  let k := 2*q*(0+2)
  have ht := (tendsto_rpow_atTop (show 0<ε/24 by positivity)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [calibrated_linearExcess_mass hε hu q fam,ht.eventually_ge_atTop (k:ℝ)] with d h hd f
  rw [firstLinearDiagrams,Finset.sum_filter]
  apply le_trans _ (h k (by dsimp [k]; positivity) hd)
  apply Finset.sum_le_sum
  intro X _
  split_ifs
  · exact (abs_firstNonbackTerm_le ε d (m d) X).trans (signedCollisionTerm_abs_le f _ X)
  · exact le_rfl

/-- Signed finite sum after removing both controlled families of Wick diagrams. -/
noncomputable def firstResidualTrace (f : DerivationTree →₀ ℝ) (ε η : ℝ) (d m q : ℕ) :=
  firstUnpairedRemainder f ε d m q ⌊(d:ℝ)^(η/100)⌋₊ (markedTreeCutoff η d) (firstLinearDiagrams f q)

/-- Two unconditional bounds remove the full-size linear-excess sector and
the polynomial-size sector with short unmatched cost from the actual trace. -/
theorem calibrated_first_residual_trace_error {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    (hη : 0<η) (huη : η≤1/4) {q : ℕ} (hq : 0< q)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      |(∫ v : Fin (m d) → Fin d → ℝ, let A := nonbacktrackingDifference ε f v
        ((A*A.transpose)^q).trace ∂gaussianSample d (m d)) - firstResidualTrace f ε η d (m d) q| ≤
          2*(d:ℝ)^(1+(η-1)*q)+4*(d:ℝ)^(1-(q:ℝ)) := by
  filter_upwards [calibrated_first_unpaired_error hε hu hs hη huη hq fam,
    calibrated_first_linear_excess hε hu hq fam] with d h ha f
  exact (h (firstLinearDiagrams f q)).trans (add_le_add le_rfl ha)

/-- A one-sided bound on the remaining signed diagrams suffices for the
original nonbacktracking matrix, at the inverse-square failure budget. -/
theorem first_nonbacktracking_of_signed_trace {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    (hη : 0<η) (huη : η≤1/4) {q : ℕ} (hq : 0< q) (horder : 5≤2*(q:ℝ)*η)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hrem : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      firstResidualTrace f ε η d (m d) (2*q) ≤ (d:ℝ)^(2+(η-1)*((2*q:ℕ):ℝ))) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/256 < ‖nonbacktrackingDifference ε f v‖} ≤
        ENNReal.ofReal (1/(16*(d:ℝ)^2)) :=
  calibrated_first_nonbacktracking_of_remainder hε hu hs hη huη hq horder fam
    (fun d => firstLinearDiagrams (retainedWith ε b (witness hε hu).size d) (2*q))
    (calibrated_first_linear_excess hε hu (by omega : 0<2*q) fam) hrem

/-- The low-level task follows from the narrower scalar sum at the first
location and the frequency-restricted matrix bound at the later locations. -/
theorem lowLevelTail_of_first_trace_and_later {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {q : ℕ} (hq : 0< q) (horder : 5≤2*(q:ℝ)*(ε/8))
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hrem : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      firstResidualTrace f ε (ε/8) d (m d) (2*q) ≤ (d:ℝ)^(2+(ε/8-1)*((2*q:ℕ):ℝ)))
    (hlater : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ s ∈ Finset.Icc 2 (2*(12*degree ε d+2)), gaussianSample d (m d)
        {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 < ‖frequencyNonfreshDifference ε f s v‖} ≤
          ENNReal.ofReal (1/(16*(d:ℝ)^2))) :
    LowLevelTail ε m b (witness hε hu).size := by
  apply lowLevelTail_of_lowResidual hε hu hs fam
  filter_upwards [first_nonbacktracking_of_signed_trace hε hu hs (show 0<ε/8 by positivity)
    (by linarith : ε/8≤1/4) hq horder fam hrem,hlater] with d hfirst hl s hloc
  by_cases hh : s=1
  · subst s
    simpa only [lowResidual,ite_true] using hfirst
  · have hloc' := Finset.mem_Icc.mp hloc
    simpa only [lowResidual,ite_eq_right hh] using hl s (Finset.mem_Icc.mpr ⟨by omega,hloc'.2⟩)

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_nonback_single_cell` -/

section

/-! # Exact contraction at a shared unit Hermite cell

A pair that shares only one positive cell, with degree one in each tree,
has two physical Fourier terms. Removing this cell contributes the
Gaussian variance, while its degree-two term keeps coefficient one. -/

open MeasureTheory
open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)

open private singleNorm from roadmap.critical_fluctuation_first

variable {d m : ℕ}

/-- Replace one degree in a physical Fourier array. -/
def replaceCell (F : FourierIndex d m) (r : Fin m) (c : Fin d) (n : Fin 3) : FourierIndex d m :=
  fun s b => if (s,b)=(r,c) then n else F s b

private noncomputable def cellFactor (F : FourierIndex d m) (v : Fin m → Fin d → ℝ) (w : Fin m × Fin d) : ℝ :=
  (sampleHermite d (F w.1 w.2)).eval (v w.1 w.2)

private theorem hermite_cells (F : FourierIndex d m) (v : Fin m → Fin d → ℝ) :
    coordinateHermite F v = ∏ w,cellFactor F v w := by
  rw [Fintype.prod_prod_type]
  rfl

private theorem hermite_replaceCell (F : FourierIndex d m) (r : Fin m) (c : Fin d) (n : Fin 3)
    (v : Fin m → Fin d → ℝ) :
    coordinateHermite (replaceCell F r c n) v =
      (∏ w ∈ Finset.univ.erase (r,c),cellFactor F v w) * (sampleHermite d n).eval (v r c) := by
  rw [hermite_cells,←Finset.prod_erase_mul _ _ (Finset.mem_univ (r,c))]
  congr 1
  · apply Finset.prod_congr rfl
    intro w hw
    simp [cellFactor,replaceCell,(Finset.mem_erase.mp hw).1]
  · simp [cellFactor,replaceCell]

theorem single_cell_product {t u : DerivationTree} (L : CactusPair t u d m) (r : Fin m) (c : Fin d)
    (hl : leftIndex L r c=1) (hr : rightIndex L r c=1)
    (haway : ∀ s b,(s,b)≠(r,c) → leftIndex L s b=0 ∨ rightIndex L s b=0)
    (v : Fin m → Fin d → ℝ) :
    L.weight v = coordinateHermite (replaceCell (pairIndex L) r c 2) v +
      (1/(d:ℝ))*coordinateHermite (replaceCell (pairIndex L) r c 0) v := by
  unfold PairLabeling.weight
  rw [(Cactus.encode t).toShape.labelingWeight_eq_coordinateHermite (Cactus.encode_index_le_two t),
    (Cactus.encode u).toShape.labelingWeight_eq_coordinateHermite (Cactus.encode_index_le_two u)]
  change coordinateHermite (leftIndex L) v * coordinateHermite (rightIndex L) v = _
  rw [hermite_replaceCell,hermite_replaceCell,hermite_cells,hermite_cells,←Finset.prod_mul_distrib,
    ←Finset.prod_erase_mul _ _ (Finset.mem_univ (r,c))]
  have he : (∏ w ∈ Finset.univ.erase (r,c),cellFactor (leftIndex L) v w*cellFactor (rightIndex L) v w) =
      ∏ w ∈ Finset.univ.erase (r,c),cellFactor (pairIndex L) v w := by
    apply Finset.prod_congr rfl
    intro w hw
    by_cases ha : leftIndex L w.1 w.2=0
    · simp [cellFactor,pairIndex,ha]
    · have hb := (haway w.1 w.2 (Finset.mem_erase.mp hw).1).resolve_left ha
      simp [cellFactor,pairIndex,ha,hb]
  rw [he]
  simp [cellFactor,hl,hr,sampleHermite]
  ring

private theorem hermite_energy_replace (F : FourierIndex d m) (r : Fin m) (c : Fin d) (n : Fin 3) :
    (∫ v,coordinateHermite (replaceCell F r c n) v ^ 2 ∂gaussianSample d m) =
      (∏ w ∈ Finset.univ.erase (r,c),singleNorm d (F w.1 w.2))*singleNorm d n := by
  rw [integral_coordinateHermite_sq]
  change (∏ s,∏ b,singleNorm d (replaceCell F r c n s b))=_
  rw [←Fintype.prod_prod_type (f:=fun w => singleNorm d (replaceCell F r c n w.1 w.2)),
    ←Finset.prod_erase_mul _ _ (Finset.mem_univ (r,c))]
  congr 1
  · apply Finset.prod_congr rfl
    intro w hw
    simp [replaceCell,(Finset.mem_erase.mp hw).1]
  · simp [replaceCell]

/-- The squared energies of the two terms in the shared-unit expansion
are two and one times the product of the individual tree energies. -/
theorem single_cell_branch_energies {t u : DerivationTree} (L : CactusPair t u d m) (r : Fin m) (c : Fin d)
    (hl : leftIndex L r c=1) (hr : rightIndex L r c=1)
    (haway : ∀ s b,(s,b)≠(r,c) → leftIndex L s b=0 ∨ rightIndex L s b=0) :
    let N := (Cactus.encode t).toShape.hermiteNorm d*(Cactus.encode u).toShape.hermiteNorm d
    (∫ v,coordinateHermite (replaceCell (pairIndex L) r c 2) v ^ 2 ∂gaussianSample d m)=2*N ∧
      (1/(d:ℝ))^2*(∫ v,coordinateHermite (replaceCell (pairIndex L) r c 0) v ^ 2 ∂gaussianSample d m)=N := by
  let A := (∏ w ∈ Finset.univ.erase (r,c),singleNorm d (pairIndex L w.1 w.2))
  have hn (T : BipartiteShape) (hT : ∀ a b,T.index a b ≤ 2)
      (s : Fin T.squares ↪ Fin m) (b : Fin T.circles ↪ Fin d) :
      (∏ w : Fin m × Fin d,singleNorm d (T.placedIndex hT s b w.1 w.2))=T.hermiteNorm d := by
    rw [Fintype.prod_prod_type]
    exact T.prod_placedIndex hT s b (fun _ _ k => singleNorm d k) (by intros; simp [singleNorm])
  have hnorm : (Cactus.encode t).toShape.hermiteNorm d*(Cactus.encode u).toShape.hermiteNorm d=A*(1/(d:ℝ))^2 := by
    rw [←hn _ (Cactus.encode_index_le_two t) L.leftSquare L.leftCircle,
      ←hn _ (Cactus.encode_index_le_two u) L.rightSquare L.rightCircle,←Finset.prod_mul_distrib,
      ←Finset.prod_erase_mul _ _ (Finset.mem_univ (r,c))]
    change (∏ w ∈ Finset.univ.erase (r,c),singleNorm d (leftIndex L w.1 w.2)*singleNorm d (rightIndex L w.1 w.2)) *
      (singleNorm d (leftIndex L r c)*singleNorm d (rightIndex L r c))=_
    congr 1
    · apply Finset.prod_congr rfl
      intro w hw
      by_cases h : leftIndex L w.1 w.2=0
      · simp [h,pairIndex,singleNorm]
      · have g := (haway w.1 w.2 (Finset.mem_erase.mp hw).1).resolve_left h
        simp [h,g,pairIndex,singleNorm]
    · simp [hl,hr,singleNorm,pow_two]
  dsimp only
  rw [hnorm,hermite_energy_replace,hermite_energy_replace]
  change A*singleNorm d 2=2*(A*(1/(d:ℝ))^2) ∧ (1/(d:ℝ))^2*(A*singleNorm d 0)=A*(1/(d:ℝ))^2
  constructor <;> norm_num [singleNorm,Nat.factorial] <;> ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_glue_contraction` -/

section

/-! # The two signed Hermite fields at a single shared glue cell

When the glue is the only shared coordinate label, a genuine Gaussian-cell
overlap has one quadratic branch and one contraction. The exact matrix
decomposition retains the cap-minus-short multiplier on each labeled pair. -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (leftIndex rightIndex)

variable {f : DerivationTree →₀ ℝ} {d m : ℕ}

/-- The common boundary column is the only possible location of a contraction. -/
def glueOverlap (z : PairRecord f d m) : Prop := circleRepeats z.2.2=0 ∧ ¬cellsDisjoint z.2.2

/-- The physical sample row witnessing the common boundary incidence. -/
noncomputable def overlapRow (z : PairRecord f d m) (h : glueOverlap z) : Fin m :=
  (single_glue_overlap z h.1 h.2).choose

theorem overlapRow_spec (z : PairRecord f d m) (h : glueOverlap z) :
    leftIndex z.2.2 (overlapRow z h) z.glue=1 ∧ rightIndex z.2.2 (overlapRow z h) z.glue=1 ∧
    ∀ s c,(s,c)≠(overlapRow z h,z.glue) → leftIndex z.2.2 s c=0 ∨ rightIndex z.2.2 s c=0 :=
  (single_glue_overlap z h.1 h.2).choose_spec

noncomputable def glueBranch (z : PairRecord f d m) (h : glueOverlap z) (n : Fin 3) : FourierIndex d m :=
  replaceCell (pairIndex z.2.2) (overlapRow z h) z.glue n

theorem glue_branch_weight (z : PairRecord f d m) (h : glueOverlap z) (v : Fin m → Fin d → ℝ) :
    z.2.2.weight v = coordinateHermite (glueBranch z h 2) v + (1/(d:ℝ))*coordinateHermite (glueBranch z h 0) v := by
  obtain ⟨hl,hr,ha⟩ := overlapRow_spec z h
  exact single_cell_product z.2.2 _ _ hl hr ha v

theorem glue_branch_energies (z : PairRecord f d m) (h : glueOverlap z) :
    let N := (Cactus.encode z.1.val).toShape.hermiteNorm d*(Cactus.encode z.2.1.val).toShape.hermiteNorm d
    (∫ v,coordinateHermite (glueBranch z h 2) v ^2 ∂gaussianSample d m)=2*N ∧
      (1/(d:ℝ))^2*(∫ v,coordinateHermite (glueBranch z h 0) v ^2 ∂gaussianSample d m)=N := by
  obtain ⟨hl,hr,ha⟩ := overlapRow_spec z h
  exact single_cell_branch_energies z.2.2 _ _ hl hr ha

/-- The original signed amplitudes supported on the zero-extra-column
overlap pairs, after selecting one of their two Hermite branches. -/
noncomputable def glueBranchField (ε : ℝ) (f : DerivationTree →₀ ℝ) (n : Fin 3)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑ z : PairRecord f d m, if h : glueOverlap z then
    if terminalNonback z ∧ z.source=i ∧ z.target=j then
      terminalAmplitude (d:=d) ε f z.1 z.2.1 * coordinateHermite (glueBranch z h n) v else 0
    else 0

/-- Exact signed decomposition of the contact remainder. The third field
has lost its glue cell and retains its Gaussian contraction coefficient. -/
theorem remaining_contacts_glue_expansion (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    remainingPaidContacts ε f v =
      pairSector f (terminalAmplitude (d:=d) ε f) (fun z => (terminalNonback z ∧ ¬paidContacts z) ∧ ¬glueOverlap z) v +
      glueBranchField ε f 2 v + (1/(d:ℝ)) • glueBranchField ε f 0 v := by
  ext i j
  simp only [remainingPaidContacts,pairSector,glueBranchField,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hg : glueOverlap z
  · have hnp : ¬paidContacts z := fun h => hg.2 h.1
    by_cases ha : terminalNonback z ∧ z.source=i ∧ z.target=j
    · simp only [hg,hnp,ha.1,ha.2.1,ha.2.2,and_self,not_false_eq_true,not_true_eq_false,and_false,
        false_and,ite_false,ite_true,dite_true,zero_add]
      rw [glue_branch_weight z hg v]
      ring
    · have ha' : ¬((terminalNonback z ∧ ¬paidContacts z) ∧ z.source=i ∧ z.target=j) :=
        fun h => ha ⟨h.1.1,h.2⟩
      simp [hg,ha,ha']
  · simp [hg]

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_chaos_moments` -/

section

/-! # Even moments of signed matrices in one physical Hermite degree

Applying the Gaussian divergence estimate to a gradient recovers the
original homogeneous field. Its exact gradient energy cancels the degree
factor at each step. The estimate applies to any finite output family
and all the dependent entries on the original sample. -/

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph GaussianMehler GaussianCreationMoment GaussianPolynomialEnergy

variable {d m : ℕ}

/-- At chaos degree n the squared Hilbert norm has q-th-to-first
moment ratio at most (8q)^(nq), uniformly in both sample and matrix size. -/
theorem homogeneous_sample_moment (hd : 0< d) (n q : ℕ) {I : Type} [Fintype I]
    (P : I → SamplePoly d m) (hP : ∀i,P i∈chaosSubmodule d n) :
    expectation d m ((hilbertEnergyPolynomial P)^q) ≤
      ((8*(q:ℝ))^n * expectation d m (hilbertEnergyPolynomial P))^q := by
  induction n generalizing I with
  | zero =>
    have hc (i : I) (v : Fin m → Fin d → ℝ) :
        MvPolynomial.eval (fun x => v x.1 x.2) (P i)=MvPolynomial.eval 0 (P i) := by
      rw [VerticalLongNormalOccupied.eq_C_eval_of_mem_chaos_zero d (P i) (hP i) 0,
        MvPolynomial.eval_C,MvPolynomial.eval_C]
    simp only [expectation,LinearMap.coe_mk,AddHom.coe_mk,hilbertEnergyPolynomial,map_pow,map_sum,hc,
      integral_const,probReal_univ,one_smul,pow_zero,one_mul,le_refl]
  | succ n ih =>
    let N := ((n+1:ℕ):ℝ)
    let F := fun r i => MvPolynomial.pderiv r (P i)
    let D := fun z : I × (Fin m × Fin d) => F z.2 z.1
    have hF r i : F r i ∈ chaosSubmodule d n := pderiv_mem_chaosSubmodule d (n+1) _ (hP i) r
    have hN : 0< N := by dsimp [N]; positivity
    have hd0 : (0:ℝ)< d := by exact_mod_cast hd
    have he i : divergencePolynomial d F i = N • P i := chaos_number (n+1) (P i) (hP i)
    have hdiv : divergenceEnergyPolynomial d F = N^2 • hilbertEnergyPolynomial P := by
      simp only [divergenceEnergyPolynomial,he,_root_.smul_pow,hilbertEnergyPolynomial,Finset.smul_sum]
    have hgrad : fieldEnergyPolynomial F = hilbertEnergyPolynomial D := by
      rw [fieldEnergyPolynomial,hilbertEnergyPolynomial,Fintype.sum_prod_type]
    have hE : (d:ℝ)⁻¹*expectation d m (hilbertEnergyPolynomial D)=N*expectation d m (hilbertEnergyPolynomial P) := by
      simp only [hilbertEnergyPolynomial]
      rw [Fintype.sum_prod_type]
      simp only [D,F,map_sum,Finset.mul_sum (a:=N)]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => gradient_energy_of_number_eigenvector (P i) N (chaos_number (n+1) _ (hP i))
    have hdE : expectation d m (hilbertEnergyPolynomial D)= (d:ℝ)*N*expectation d m (hilbertEnergyPolynomial P) := by
      calc _ = (d:ℝ)*((d:ℝ)⁻¹*expectation d m (hilbertEnergyPolynomial D)) := by field_simp
           _ = _ := by rw [hE]; ring
    have h := divergence_chaos_moment_le n F hF q
    rw [hdiv,hgrad,_root_.smul_pow,map_smul,smul_eq_mul] at h
    have hD := ih D (fun z => hF z.2 z.1)
    apply le_of_mul_le_mul_left (a:=(N^2)^q) _ (pow_pos (sq_pos_of_pos hN) _)
    apply (h.trans (mul_le_mul_of_nonneg_left hD (by positivity))).trans_eq
    rw [hdE,pow_succ,←mul_pow,←mul_pow]
    congr 1
    change (8*(q:ℝ)*((n:ℝ)+1)/d)*_ = _
    rw [show (n:ℝ)+1=N from (Nat.cast_succ n).symm]
    field_simp
    ring

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_index` -/

section

/-! # The physical Fourier index of a selected glue branch -/
open scoped Classical
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative

noncomputable def glueIndex {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) (n : Fin 3) : FourierIndex d m :=
  if hz : glueOverlap z then glueBranch z hz n else 0

end EllipsoidFitting.Roadmap.FirstFluctuation

end
