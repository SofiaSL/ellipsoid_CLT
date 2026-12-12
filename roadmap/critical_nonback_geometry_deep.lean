import roadmap.critical_remainder_first_mean
import roadmap.critical_fluctuation_profile
import roadmap.critical_fluctuation_first_high_tail
import roadmap.critical_nonback_deficit_mass
import roadmap.critical_remainder_backtrack
import roadmap.critical_nonback_geometry
import roadmap.critical_remainder_word_mass

/-!
# Critical nonback geometry deep

This module collects the following parts, each in its own section:

- `critical_fluctuation_residual`: The remaining signed field in the low-level operator estimate
- `critical_nonback_deficit_calibrated`: The full-witness linear-excess sector
- `critical_nonback_deficit_dense`: Dense identifications through the full low-level word length
- `critical_nonback_moment_mask`: Word masks in the actual nonbacktracking trace
- `critical_nonback_geometry_deep`: Removing repeated-circle sectors from the signed first collision
-/

/-! ## `critical_fluctuation_residual` -/

section

/-! # The remaining signed field in the low-level operator estimate

At the first location the centered diagonal backtracks meet the operator
budget at full tree size. At later locations the signed part outside the
tree-frequency bounds meets the budget on one event over the whole block.
The remaining per-location estimate implies the original low-level task. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.HorizontalTasks
open Quantitative EllipsoidFitting.Graph ProperRecursion HorizontalJoin ShortTrees
  OriginalEstimatesProof FirstFluctuation ShortCollision
open private calibrated_backtrack_inputs from roadmap.critical_window_construction

/-- Sum the nonfresh joins on the allowed words and subtract the preceding
chain with the same restrictions at its own length. -/
noncomputable def frequencyNonfreshDifference {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  let keep := fun (j : ℕ) (w : Fin j → f.support) =>
    allowedTail ε d w ∧ ¬outsideFrequencyBounds d (degree ε d) j w
  nonfreshSelection ε f (keep s) v - selectedWords f (keep (s-1)) v

private noncomputable def shortCorrection {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  if (s:ℝ)+2 ≤ (d:ℝ)^((ε/16)/100)
    then randomCollisionPart (shortInput (markedTreeCutoff (ε/16) d) f) s v else 0

/-- Exact same-sample expansion at every location after the first. -/
theorem frequencyRemainder_eq_signed {d m s : ℕ} (hd : 0< d) (hm : 0 < m) (hs : 2 ≤ s)
    (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    frequencyRemainder ε f s v = frequencyNonfreshDifference ε f s v -
      (if (s:ℝ)+2 ≤ (d:ℝ)^((ε/16)/100)
       then randomCollisionPart (shortInput (markedTreeCutoff (ε/16) d) f) s v else 0) := by
  have hzero : (Matrix.of fun i j => ∫ x,matchedRemainder ε f s x i j ∂gaussianSample d m) = 0 := by
    ext i j
    exact matchedRemainder_mean hd hm hs ε f i j
  rw [frequencyRemainder,centered_sub_contribution (by omega : 0< s),
    ite_eq_right (by omega : ¬s-1=0),hzero,sub_zero]
  rfl

/-- The remaining random matrix on the witness. At later locations it consists
entirely of the selected nonfresh joins less their preceding chain. -/
noncomputable def lowResidual {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (s : ℕ) (v : Fin m → Fin d → ℝ) : Mat d :=
  if s=1 then nonbacktrackingDifference ε f v else frequencyNonfreshDifference ε f s v

/-- Removing the centered backtracking term at the first location costs
less than the inverse-square failure budget at radius `d^(-7/12)/128`. -/
theorem calibrated_first_nonbacktracking_remainder {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^(-(7/12:ℝ))/128 <
        ‖centeredMatchedRemainder ε f 1 v-nonbacktrackingDifference ε f v‖} ≤
        ENNReal.ofReal (1/(16*(d:ℝ)^2)) := by
  have hg := (tendsto_rpow_atTop (show 0<(ε/16)/100 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [calibrated_backtrack_seven_twelfths hε hu hs fam,
    calibrated_backtrack_inputs hε hu hs fam,hg.eventually_ge_atTop 3] with d hb ⟨hd,hm,_⟩ hg
  intro f
  apply (measure_mono ?_).trans hb
  intro v hv
  have he : centeredMatchedRemainder ε f 1 v-nonbacktrackingDifference ε f v = backtrackDifference ε f v :=
    sub_eq_iff_eq_add.mpr ((first_centered_split hε hu b hd (hd.trans_le hm) hg v).trans (add_comm _ _))
  exact lt_of_lt_of_eq hv (congrArg norm he)

/-- Each removed part meets half the centered radius with an inverse-square
failure bound, uniformly on all positive locations below dimension. -/
theorem calibrated_low_residual_error {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ s ∈ Finset.Ico 1 d, gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 <
        ‖centeredMatchedRemainder ε f s v-lowResidual ε f s v‖} ≤ ENNReal.ofReal (1/(16*(d:ℝ)^2)) := by
  have hg := (tendsto_rpow_atTop (show (0:ℝ)<1/12+ε/8 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hη : 0<ε/16 := by positivity
  have hηu : ε/16≤1/4 := by linarith
  have hscl := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [calibrated_first_nonbacktracking_remainder hε hu hs fam,
    calibrated_frequency_remainder hε hu hs fam,calibrated_short_collision_all hε hu hs hη hηu 3 fam,
    hg.eventually_ge_atTop 2,hscl.eventually_ge_atTop 32,calibrated_backtrack_inputs hε hu hs fam,
    eventually_ge_atTop (1536:ℕ)] with d hf hfreq hshort hpow h32 ⟨hD,hM,_⟩ hd f s hs'
  have hd1536 : (1536:ℝ)≤ d := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤ d := by linarith
  have hd0 : (0:ℝ)< d := by linarith
  by_cases hfirst : s=1
  · subst s
    have hr : (d:ℝ)^(-(7/12:ℝ))/128 ≤ (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 := by
      rw [show -(1/2:ℝ)+ε/8= -(7/12:ℝ)+(1/12+ε/8) by ring,Real.rpow_add hd0]
      have hh : (2:ℝ) ≤ (d:ℝ)^(1/12+ε/8) := hpow
      nlinarith only [mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hd0.le (-(7/12:ℝ)))]
    apply (measure_mono ?_).trans hf
    intro v (hv : (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 <
      ‖centeredMatchedRemainder ε f 1 v-lowResidual ε f 1 v‖)
    show (d:ℝ)^(-(7/12:ℝ))/128 < ‖centeredMatchedRemainder ε f 1 v-nonbacktrackingDifference ε f v‖
    refine hr.trans_lt ?_
    simpa only [lowResidual,ite_true] using hv
  · have hscale : (d:ℝ)⁻¹ ≤ (d:ℝ)^(-(1/2:ℝ)+ε/8) := by
      rw [←Real.rpow_neg_one]
      apply Real.rpow_le_rpow_of_exponent_le hd1
      linarith
    let r := (d:ℝ)^(-(1/2:ℝ)+ε/8)/512
    have h12 : (1536:ℝ) ≤ (d:ℝ)^11 := hd1536.trans (le_self_pow₀ hd1 (by decide))
    have hr : 3/(d:ℝ)^12 ≤ r := by
      apply le_trans _ (div_le_div_of_nonneg_right hscale (by norm_num : (0:ℝ)≤512))
      rw [pow_succ (d:ℝ) 11]
      apply (div_le_iff₀ (by positivity)).mpr
      field_simp
      linarith
    have hr' : (d:ℝ)^(-(1/2:ℝ)+ε/16)/16 ≤ r := by
      dsimp only [r]
      rw [show -(1/2:ℝ)+ε/8= (-(1/2:ℝ)+ε/16)+ε/16 by ring,Real.rpow_add hd0 (-(1/2:ℝ)+ε/16) (ε/16)]
      have hh : (32:ℝ)≤(d:ℝ)^(ε/16) := h32
      nlinarith only [mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hd0.le (-(1/2:ℝ)+ε/16))]
    have h13 : (192:ℝ) ≤ (d:ℝ)^13 := by
      exact (show (192:ℝ)≤ d by linarith).trans (le_self_pow₀ hd1 (by decide))
    have hb : 6/(d:ℝ)^15 ≤ 1/(32*(d:ℝ)^2) := by
      rw [show (d:ℝ)^15=(d:ℝ)^13*(d:ℝ)^2 by ring]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right h13 (sq_nonneg (d:ℝ))]
    have hb' : (d:ℝ)^(-(3:ℝ)) ≤ 1/(32*(d:ℝ)^2) := by
      rw [Real.rpow_neg hd0.le,Real.rpow_ofNat,←one_div]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right (show (32:ℝ)≤ d by linarith) (sq_nonneg (d:ℝ))]
    let A (v : Fin (m d) → Fin d → ℝ) := centeredMatchedRemainder ε f s v
    let F (v : Fin (m d) → Fin d → ℝ) := frequencyRemainder ε f s v
    let C (v : Fin (m d) → Fin d → ℝ) := shortCorrection ε f s v
    have hloc := Finset.mem_Ico.mp hs'
    have he (v) : A v-lowResidual ε f s v = (A v-F v)-C v := by
      rw [lowResidual,ite_eq_right hfirst]
      dsimp only [F,C,shortCorrection]
      rw [frequencyRemainder_eq_signed hD (hD.trans_le hM) (by omega : 2 ≤ s)]
      abel
    have hA : gaussianSample d (m d) {v | r < ‖A v-F v‖} ≤ ENNReal.ofReal (1/(32*(d:ℝ)^2)) := by
      apply (measure_mono ?_).trans (hfreq.trans (ENNReal.ofReal_le_ofReal hb))
      intro v hv
      exact ⟨s,hs',hr.trans_lt hv⟩
    have hC : gaussianSample d (m d) {v | r < ‖C v‖} ≤ ENNReal.ofReal (1/(32*(d:ℝ)^2)) := by
      apply (measure_mono ?_).trans (hshort.trans (ENNReal.ofReal_le_ofReal hb'))
      intro v hv
      refine ⟨s,hs',hr'.trans_lt ?_⟩
      change r < ‖shortCorrection ε f s v‖ at hv
      unfold shortCorrection at hv
      split at hv
      · exact hv
      · rw [norm_zero] at hv
        exact False.elim (hv.not_ge (by dsimp [r]; positivity))
    have hsub : {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 < ‖A v-lowResidual ε f s v‖} ⊆
        {v | r < ‖A v-F v‖} ∪ {v | r < ‖C v‖} := by
      intro v (hv : (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 < ‖A v-lowResidual ε f s v‖)
      by_contra h
      have hh : ¬(r<‖A v-F v‖ ∨ r<‖C v‖) := h
      have hn := (norm_sub_le (A v-F v) (C v)).trans
        (add_le_add (le_of_not_gt (not_or.mp hh).1) (le_of_not_gt (not_or.mp hh).2))
      rw [←he] at hn
      try simp only [Set.mem_ofPred_eq] at hv
      exact hv.not_ge (hn.trans_eq (by dsimp [r]; ring))
    apply (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hA hC).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- It suffices to concentrate the first nonbacktracking difference and the
frequency-restricted signed field at the remaining positive locations. -/
theorem lowLevelTail_of_lowResidual {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hres : ∀ᶠ d : ℕ in atTop, ∀ s ∈ Finset.Icc 1 (2*(12*degree ε d+2)),
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 <
        ‖lowResidual ε (retainedWith ε b (witness hε hu).size d) s v‖} ≤ ENNReal.ofReal (1/(16*(d:ℝ)^2))) :
    LowLevelTail ε m b (witness hε hu).size := by
  apply lowLevelTail_of_centered_matched hε hu hs fam
  filter_upwards [hres,calibrated_low_residual_error hε hu hs fam,low_horizon_lt_dimension hε hu]
    with d hres herr hd s hloc
  let f := retainedWith ε b (witness hε hu).size d
  let A (v : Fin (m d) → Fin d → ℝ) := centeredMatchedRemainder ε f s v
  let W (v : Fin (m d) → Fin d → ℝ) := lowResidual ε f s v
  let r := (d:ℝ)^(-(1/2:ℝ)+ε/8)/256
  have hloc' := Finset.mem_Icc.mp hloc
  have he := herr s (Finset.mem_Ico.mpr ⟨hloc'.1,hloc'.2.trans_lt hd⟩)
  have hsub : {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/128 < ‖A v‖} ⊆
      {v | r < ‖A v-W v‖} ∪ {v | r < ‖W v‖} := by
    intro v (hv : (d:ℝ)^(-(1/2:ℝ)+ε/8)/128 < ‖A v‖)
    by_contra h
    have hh : ¬(r<‖A v-W v‖ ∨ r<‖W v‖) := h
    have hn := (norm_add_le (A v-W v) (W v)).trans
      (add_le_add (le_of_not_gt (not_or.mp hh).1) (le_of_not_gt (not_or.mp hh).2))
    rw [sub_add_cancel] at hn
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge (hn.trans_eq (by dsimp [r]; ring))
  apply (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add he (hres s hloc)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end EllipsoidFitting.Roadmap.HorizontalTasks

end

/-! ## `critical_nonback_deficit_calibrated` -/

section

/-! # The full-witness linear-excess sector

The sixth power of the tree cutoff fits in dimension for every positive
window slack. This also absorbs the destination-block choices for a growing
number of trees per Wick word. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical HorizontalTasks
  FirstFluctuation Quantitative.polynomialWitness

private theorem witness_enumeration_room {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (q : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 0< k → (k:ℝ)≤(d:ℝ)^(ε/24) →
      (240*2^12*(4*k)^4*5^q)^10*(4*(k*(witness hε hu).size d)+1)^6≤ d := by
  let a := ε/24
  let B := 8*(witnessCutoff+1)+1
  let C := ((240:ℝ)*2^12*4^4*5^q)^10*B^6
  have hB : 0≤ B := by dsimp [B]; linarith only [witnessCutoff_pos]
  have hC : 0≤ C := by dsimp [C]; positivity
  have ht := (tendsto_rpow_atTop (show 0<ε/12 by positivity)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop C,eventually_ge_atTop (1:ℕ)] with d hbig hd k hk hk'
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  let x := (d:ℝ)^(exponent ε)
  let u := (d:ℝ)^a
  have hx : 1≤ x := Real.one_le_rpow hd1 (exponent_pos hu).le
  have hu' : 1≤ u := Real.one_le_rpow hd1 (by dsimp [a]; positivity)
  have hk1 : (1:ℝ)≤ k := by exact_mod_cast hk
  have hS := (witness_size_le hε hu d).trans
    (mul_le_mul_of_nonneg_left (degree_bounds hu hd).2 (by linarith only [witnessCutoff_pos]))
  change ((witness hε hu).size d:ℝ) ≤ (witnessCutoff+1)*(2*x) at hS
  have hS' : 4*((k:ℝ)*((witness hε hu).size d:ℝ))+1 ≤ B*k*x := by
    dsimp only [B]
    nlinarith only [mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg k),one_le_mul_of_one_le_of_one_le hk1 hx]
  have hp : u^46*x^6*(d:ℝ)^(ε/12) = d := by
    dsimp only [x,u,a]
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0,←Real.rpow_add hd0]
    rw [show ε/24*(46:ℕ)+exponent ε*(6:ℕ)+ε/12=1 by unfold exponent; push_cast; ring,Real.rpow_one]
  have hlarge : C ≤ (d:ℝ)^(ε/12) := hbig
  have hreal : ((240:ℝ)*2^12*(4*(k:ℝ))^4*5^q)^10*(4*((k:ℝ)*((witness hε hu).size d:ℝ))+1)^6 ≤ d := by
    calc _ ≤ ((240:ℝ)*2^12*(4*(k:ℝ))^4*5^q)^10*(B*k*x)^6 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hS' _) (by positivity)
         _ = C*(k:ℝ)^46*x^6 := by dsimp only [C]; ring
         _ ≤ C*u^46*x^6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg k) hk' _) hC) (by positivity)
         _ ≤ _ := (le_of_eq (by ring : C*u^46*x^6=u^46*x^6*C)).trans
              ((mul_le_mul_of_nonneg_left hlarge (by positivity)).trans_eq hp)
  exact_mod_cast hreal

/-- The bound is uniform over all positive replicated lengths up to d^(ε/24).
It uses both witness schedules and the entire supported tree-size range. -/
theorem calibrated_linearExcess_mass {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (q : ℕ)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ k : ℕ, 0< k → (k:ℝ)≤(d:ℝ)^(ε/24) →
        (∑ X : SupportedOriginalWickInput f k, if linearExcess q X then supportedOriginalWickWeight d (m d) X else 0) ≤
          4*(d:ℝ)^(1-(q:ℝ)) := by
  let P := witness hε hu
  have hdata : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧ (∀ᶠ d in atTop, ∀ j, |b d j|≤5) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨P.endpointPrimalAdmissible,P.eventually_primal_coefficients.mono fun _ h => h.2⟩
    · exact ⟨P.endpointDualAdmissible,P.eventually_dual_coefficients.mono fun _ h => h.2⟩
  filter_upwards [witness_enumeration_room hε hu q,feedback_dimensions hdata.1,hdata.2,
    eventually_ge_atTop (1:ℕ)] with d hroom hm hb hd f k hk hkd
  apply linearExcess_mass hk hd (f:=f) (M:=k*P.size d)
    ((div_le_iff₀ (by positivity : 0<(d:ℝ)^2)).mpr (by exact_mod_cast (show m d≤1*d^2 by simpa using hm.2.1)))
    (retained_coefficient_abs_le _ _ _ _ hb) _ (hroom k hk hkd)
  intro w
  calc _ ≤ ∑ _i : Fin k,P.size d :=
            Finset.sum_le_sum (fun i _ => retained_support_cost _ _ _ _ _ (w i).property)
       _ = _ := by simp

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_nonback_deficit_dense` -/

section

/-! # Dense identifications through the full low-level word length

A word of total cost R has at most R trees. Charging destination blocks to
the same cost alphabet removes the restriction on word length. On a linear
total-cost budget this controls diagrams with 9R ≤ 10(z-q) on both samples.
-/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical
  HorizontalTasks Quantitative.polynomialWitness HorizontalJoin
open private region_mass cost Z from roadmap.critical_nonback_deficit_mass

private theorem dense_payment {k R z q u l : ℕ} (hk : k≤ R) (hR : 0< R) (hz : z≤2*R+1)
    (h : 9*R≤2*l*(z-q)) (hRpay : R≤ u*(z-q)) :
    2^(R+z)*48^R*5^R*((z+1)*2^(5*R)*(4*k)^(4*R)*(4*R+1)^(R/2+z)) ≤
      ((240*2^12*5^q)^u*(4*R+1)^(l+1))^(z-q) := by
  let e := z-q
  let B := 4*R+1
  let A := 240*2^12*5^q
  have hq : q≤ z := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn.le,Nat.mul_zero] at h
    omega
  have h5 (n : ℕ) : 4*n+1 ≤ 5^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hb : 2^(R+z)*(z+1)*2^(5*R) ≤ (2^12)^R := by
    calc _ ≤ 2^(R+z)*2^z*2^(5*R) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
         _ ≤ _ := by rw [←pow_add,←pow_add,←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : (4*k)^(4*R)*B^(R/2+z) ≤ (5^q)^R*(B^(l+1))^e := by
    calc _ ≤ B^(4*R)*B^(R/2+z) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by dsimp [B]; omega) _)
         _ ≤ B^(q+(l+1)*e) := by rw [←pow_add]; exact Nat.pow_le_pow_right (by dsimp [B]; omega) (by rw [Nat.add_mul,Nat.one_mul]; dsimp [e]; rw [Nat.mul_assoc] at h; omega)
         _ ≤ _ := by
           rw [pow_add,pow_mul,←pow_mul 5 q R,Nat.mul_comm q R,pow_mul]
           exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h5 R) _)
  calc _ = (2^(R+z)*(z+1)*2^(5*R))*(48^R*5^R)*((4*k)^(4*R)*B^(R/2+z)) := by dsimp [B]; ring
       _ ≤ (2^12)^R*(48^R*5^R)*((5^q)^R*(B^(l+1))^e) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hb) hc
       _ = A^R*(B^(l+1))^e := by dsimp only [A]; rw [show (240:ℕ)=48*5 by decide]; simp only [mul_pow]; ring
       _ ≤ _ := by
         change A^R*(B^(l+1))^e ≤ (A^u*B^(l+1))^e
         rw [mul_pow (A^u) (B^(l+1)),←pow_mul A u e]
         exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by dsimp [A]; positivity : 0< A) hRpay)

/-- Total cost and excess of a diagram, with no cap on the number of trees. -/
def denseAtCost {k : ℕ} {f : DerivationTree →₀ ℝ} (q M : ℕ) (X : SupportedOriginalWickInput f k) : Prop :=
  cost X.1 ≤ M ∧ 9*cost X.1 ≤ 10*(Z X-q)

/-- Finite dimension bound independent of the word length. -/
theorem denseAtCost_mass {d m k q M : ℕ} (hk : 0< k) (hd : 0< d)
    (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1) (f : DerivationTree →₀ ℝ)
    (hc : ∀ t ∈ f.support, |f t| ≤ 5^t.cost) (hroom : (240*2^12*5^q)^2*(4*M+1)^6≤ d) :
    (∑ X : SupportedOriginalWickInput f k,
      if denseAtCost q M X then supportedOriginalWickWeight d m X else 0) ≤ 4*(d:ℝ)^(1-(q:ℝ)) := by
  let N := f.support.sup DerivationTree.cost
  have hN (w : Fin k → f.support) : ∑ i,(w i).val.cost ≤ k*N := by
    calc _ ≤ ∑ _i : Fin k,N := Finset.sum_le_sum (fun i _ => Finset.le_sup (w i).property)
         _ = _ := by simp
  apply region_mass hk hd hm f hc hN (fun R z => R≤ M ∧ 9*R≤10*(z-q))
  intro R z _ hkR hz hp
  obtain ⟨hR,h⟩ := hp
  have hr := hk.trans_le hkR
  refine ⟨by omega,(dense_payment (l:=5) (u:=2) hkR hr hz h (by omega)).trans (Nat.pow_le_pow_left ?_ (z-q))⟩
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 4*R+1≤4*M+1) 6)).trans hroom

/-- At every positive word length, the total absolute mass with cost ≤ A K
and excess ≥ nine tenths of cost is at most four times the trace budget.
Here A may be any fixed natural number and K is the actual witness degree. -/
theorem calibrated_denseAtCost_mass {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (q A : ℕ)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ k : ℕ, 0< k → (∑ X : SupportedOriginalWickInput f k,
        if denseAtCost q (A*degree ε d) X then supportedOriginalWickWeight d (m d) X else 0) ≤
          4*(d:ℝ)^(1-(q:ℝ)) := by
  let P := witness hε hu
  have hdata : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧ (∀ᶠ d in atTop, ∀ j, |b d j|≤5) := by
    rcases fam with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨P.endpointPrimalAdmissible,P.eventually_primal_coefficients.mono fun _ h => h.2⟩
    · exact ⟨P.endpointDualAdmissible,P.eventually_dual_coefficients.mono fun _ h => h.2⟩
  let C := ((240:ℝ)*2^12*5^q)^2*(8*(A:ℝ)+1)^6
  have ht := (tendsto_rpow_atTop (show 0<2*ε by positivity)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop C,feedback_dimensions hdata.1,hdata.2,eventually_ge_atTop (1:ℕ)]
    with d hbig hm hb hd f k hk
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  let x := (d:ℝ)^(exponent ε)
  have hx : 1≤ x := Real.one_le_rpow hd1 (exponent_pos hu).le
  have hK : (degree ε d:ℝ) ≤ 2*x := (degree_bounds hu hd).2
  have hc : 4*((A:ℝ)*(degree ε d:ℝ))+1 ≤ (8*(A:ℝ)+1)*x := by
    nlinarith only [mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg A),hx]
  have hx6 : x^6*(d:ℝ)^(2*ε)=d := by
    dsimp only [x]
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0,show exponent ε*(6:ℕ)+2*ε=1 by unfold exponent; push_cast; ring,Real.rpow_one]
  apply denseAtCost_mass hk hd
    ((div_le_iff₀ (by positivity : 0<(d:ℝ)^2)).mpr (by exact_mod_cast (show m d≤1*d^2 by simpa using hm.2.1)))
    f (retained_coefficient_abs_le _ _ _ _ hb)
  have hreal : ((240:ℝ)*2^12*5^q)^2*(4*((A:ℝ)*(degree ε d:ℝ))+1)^6 ≤ d := by
    calc _ ≤ ((240:ℝ)*2^12*5^q)^2*((8*(A:ℝ)+1)*x)^6 := by gcongr
         _ = x^6*C := by dsimp [C]; ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left (show C≤(d:ℝ)^(2*ε) from hbig) (by positivity)).trans_eq hx6
  exact_mod_cast hreal

/-- The full signed trace with precisely the high-deficit, bounded-total-cost
summands removed. Both native random collision sectors keep their signs. -/
noncomputable def remainingDenseTrace (f : DerivationTree →₀ ℝ) (d m n q M : ℕ) : ℝ :=
  ∑ C : Fin (2*q) → Bool, ∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
    if denseAtCost q M X then 0 else signedCollisionTerm d m C X

/-- Uniformly at every positive location of the original full-size random
collision, the cost-restricted dense part of its moment satisfies the
dimension bound. Constants depend only on the fixed moment order. -/
theorem calibrated_dense_trace_error {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) {q : ℕ} (hq : 0< q) (A : ℕ)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ n : ℕ, |(∫ v : Fin (m d) → Fin d → ℝ, let E := randomCollisionPart f (n+1) v
        ((E*E.transpose)^q).trace ∂gaussianSample d (m d)) -
          remainingDenseTrace f d (m d) n q (A*degree ε d)| ≤
            (2:ℝ)^(2*q)*(4*(d:ℝ)^(1-(q:ℝ))) := by
  filter_upwards [calibrated_denseAtCost_mass hε hu q A fam] with d h f n
  rw [trace_eq_signed_terms f n hq,remainingDenseTrace,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let k := 2*q*(n+2)
  let M := A*degree ε d
  have hb (C : Fin (2*q) → Bool) :
      |(∑ X : SupportedOriginalWickInput f k,signedCollisionTerm d (m d) C X) -
        (∑ X : SupportedOriginalWickInput f k,if denseAtCost q M X then 0 else signedCollisionTerm d (m d) C X)| ≤
          4*(d:ℝ)^(1-(q:ℝ)) := by
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (h k (by dsimp [k]; positivity)))
    intro X _
    change |signedCollisionTerm d (m d) C X-(if denseAtCost q M X then 0 else signedCollisionTerm d (m d) C X)| ≤
      (if denseAtCost q M X then supportedOriginalWickWeight d (m d) X else 0)
    by_cases hdense : denseAtCost q M X
    · simp only [hdense,ite_true,sub_zero]
      exact signedCollisionTerm_abs_le f C X
    · simp [hdense]
  exact (Finset.sum_le_sum (fun C _ => hb C)).trans_eq (by simp)

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_nonback_moment_mask` -/

section

/-! # Word masks in the actual nonbacktracking trace

The two filters in the first nonbacktracking difference contribute one
signed multiplier per ordered pair in each trace copy. Both the coefficient
product and the orientation of every copy are retained on the original
supported Wick input. -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof CorePhysical
  ActualMixedCollision ActualOrientedIntervals MinimalMarkedWick HorizontalJoin HorizontalChainMoments
  FirstFluctuation HorizontalTasks

private noncomputable local instance maskedTraceWickWitnessFintype {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- Native nonbacktracking collision with a deterministic multiplier on the
original ordered word. -/
noncomputable def maskedNonback {d m n : ℕ} (f : DerivationTree →₀ ℝ)
    (a : (Fin (n+2) → DerivationTree) → ℝ) (v : Fin m → Fin d → ℝ) : Mat d :=
  ∑ w : Fin (n+2) → f.support, (a (fun j => (w j).val)*(∏ j,f (w j).val)) •
    headCollisionSectorMatrix (Cactus.encode (w 0).val) (fun j => Cactus.encode (w j.succ).val) false v

/-- Product of the word multipliers after undoing the alternating transposes. -/
noncomputable def traceWordMask {q n : ℕ} (a : (Fin (n+2) → DerivationTree) → ℝ)
    (ts : Fin (2*q*(n+2)) → DerivationTree) : ℝ :=
  ∏ i, a (unflattenOriented (alternatingFlip q) ts i)

theorem abs_traceWordMask_le_one {q n : ℕ} (a : (Fin (n+2) → DerivationTree) → ℝ)
    (ha : ∀ w, |a w|≤1) (ts : Fin (2*q*(n+2)) → DerivationTree) :
    |traceWordMask a ts|≤1 := by
  rw [traceWordMask,Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => ha _)

private theorem masked_native_trace {d m q n : ℕ} (f : DerivationTree →₀ ℝ)
    (a : (Fin (n+2) → DerivationTree) → ℝ) :
    (∫ v : Fin m → Fin d → ℝ, let A := maskedNonback f a v
      ((A*A.transpose)^q).trace ∂gaussianSample d m) =
    ∑ w : Fin (2*q) → Fin (n+2) → f.support,
      (∏ i, a (fun j => (w i j).val)*(∏ j,f (w i j).val)) *
        (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i : Fin (2*q) => orientedMatrix
          (headCollisionSectorMatrix (Cactus.encode (w i 0).val)
            (fun b => Cactus.encode (w i b.succ).val) false v) (alternatingFlip q i))).prod.trace ∂gaussianSample d m) := by
  let flip := alternatingFlip q
  have hexp (v : Fin m → Fin d → ℝ) :
      ((maskedNonback f a v*(maskedNonback f a v).transpose)^q).trace =
      ∑ w : Fin (2*q) → Fin (n+2) → f.support,
          (∏ i, a (fun j => (w i j).val)*(∏ j,f (w i j).val)) *
          (List.ofFn (fun i : Fin (2*q) => orientedMatrix
            (headCollisionSectorMatrix (Cactus.encode (w i 0).val)
              (fun b => Cactus.encode (w i b.succ).val) false v) (flip i))).prod.trace := by
    rw [←product_alternatingMatrix]
    simp_rw [maskedNonback,orientedMatrix_sum,orientedMatrix_smul]
    rw [matrixProduct_sum,Matrix.trace_sum]
    simp only [matrixProduct_smul,Matrix.trace_smul,smul_eq_mul]
    rfl
  simp_rw [hexp]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro w _
    exact integral_const_mul _ _
  · intro w _
    exact ((matrixProduct_trace_isPolyFn _
      (native_oriented_sector_isPolyFn (fun i j => (w i j).val) (fun _ => false) flip)).integrable).const_mul _

private theorem masked_original_trace {d m q n : ℕ} (f : DerivationTree →₀ ℝ)
    (a : (Fin (n+2) → DerivationTree) → ℝ) :
    (∫ v : Fin m → Fin d → ℝ, let A := maskedNonback f a v
      ((A*A.transpose)^q).trace ∂gaussianSample d m) =
    ∑ w : Fin (2*q*(n+2)) → f.support, (traceWordMask a (fun j => (w j).val) * (∏ j,f (w j).val)) *
        (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i : Fin (2*q) => orientedMatrix
          (headCollisionSectorMatrix (Cactus.encode (recoveredSource (fun j => (w j).val) (alternatingFlip q) i))
            (fun b => Cactus.encode (recoveredTail (fun j => (w j).val) (alternatingFlip q) i b)) false v)
            (alternatingFlip q i))).prod.trace ∂gaussianSample d m) := by
  rw [masked_native_trace]
  let flip := alternatingFlip q
  apply Fintype.sum_equiv (orientedWordEquiv flip)
  intro w
  have hrec (i : Fin (2*q)) (j : Fin (n+2)) :
      unflattenOriented flip (fun z => (flattenOriented flip w z).val) i j = (w i j).val := by
    change (flattenOriented flip w (finProdFinEquiv (i,if flip i then j.rev else j))).val=(w i j).val
    rw [flattenOriented_place]
    cases h : flip i <;> simp only [Bool.false_eq_true,ite_false,ite_true,Fin.rev_rev]
  change _ = (traceWordMask a (fun z => (flattenOriented flip w z).val) *
    (∏ j,f (flattenOriented flip w j).val))*_
  rw [prod_flattenOriented flip w (fun t => f t.val), Finset.prod_mul_distrib]
  simp only [traceWordMask,orientedWordEquiv,Equiv.coe_fn_mk,recoveredSource,recoveredTail]
  change _ = ((∏ i,a (fun j => unflattenOriented flip (fun z => (flattenOriented flip w z).val) i j))*_)*_
  dsimp only [flip] at hrec ⊢
  simp_rw [hrec]

/-- Exact signed Wick expansion of the masked nonbacktracking moment. -/
theorem masked_nonbacktracking_trace {d m q n : ℕ} (hq : 0< q) (f : DerivationTree →₀ ℝ)
    (a : (Fin (n+2) → DerivationTree) → ℝ) :
    (∫ v : Fin m → Fin d → ℝ, let A := maskedNonback f a v
      ((A*A.transpose)^q).trace ∂gaussianSample d m) =
    ∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
      traceWordMask a X.trees * signedCollisionTerm d m (fun _ => false) X := by
  rw [masked_original_trace,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_trace_recovered_mixed_sectors _ (fun _ => false) _ (by positivity),Fintype.sum_sigma,
    Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only [signedCollisionTerm]
  by_cases hp : recoveredPatternSector (fun i => (w i).val) (fun _ => false) (alternatingFlip q) p
  · rw [ite_eq_left hp,partiallyCenteredOverlapWeight_eq_actual_surviving_wicks,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro W _
    simp only [SupportedOriginalWickInput.trees,SupportedOriginalWickInput.pattern,SupportedOriginalWickInput.witness]
    split_ifs <;> simp_all [mul_assoc]
  · simp [hp,SupportedOriginalWickInput.pattern]

theorem masked_pairs {d m : ℕ} (f : DerivationTree →₀ ℝ) (b : DerivationTree → DerivationTree → ℝ)
    (v : Fin m → Fin d → ℝ) :
    maskedNonback (n:=0) f (fun w => b (w 0) (w 1)) v =
    ∑ t ∈ f.support, ∑ u ∈ f.support, (b t u*(f t*f u)) • nonbacktrackCollisionMatrix (Cactus.encode t) (Cactus.encode u) v := by
  let H (t u : DerivationTree) := (b t u*(f t*f u)) • nonbacktrackCollisionMatrix (Cactus.encode t) (Cactus.encode u) v
  calc _ = ∑ w : Fin 2 → f.support, H (w 0).val (w 1).val := by
             apply Finset.sum_congr rfl
             intro w _
             have he : (fun j : Fin 1 => Cactus.encode (w j.succ).val) =
                 (fun _ : Fin 1 => Cactus.encode (w 1).val) := by
               funext j
               exact congrArg (fun k : Fin 2 => Cactus.encode (w k).val) (by fin_cases j; rfl)
             simp only [he,headCollisionSectorMatrix_terminal,Bool.false_eq_true,ite_false,H]
             rw [show (∏ j : Fin (0+2), f (w j).val) = f (w 0).val*f (w 1).val from Fin.prod_univ_two _]
       _ = ∑ t : f.support,∑ u : f.support, H t.val u.val := by
             rw [←(finTwoArrowEquiv f.support).symm.sum_comp,Fintype.sum_prod_type]
             rfl
       _ = _ := (Finset.sum_coe_sort f.support _).trans
             (Finset.sum_congr rfl fun t _ => Finset.sum_coe_sort f.support (H t))

private theorem filtered_pairs {d m : ℕ} (f : DerivationTree →₀ ℝ) (P : DerivationTree → Prop) [DecidablePred P]
    (v : Fin m → Fin d → ℝ) :
    nonbacktrackingCollisionLevel (f.filter P) 1 v =
    ∑ t ∈ f.support, ∑ u ∈ f.support,
      ((if P t ∧ P u then 1 else 0:ℝ)*(f t*f u)) • nonbacktrackCollisionMatrix (Cactus.encode t) (Cactus.encode u) v := by
  let g := f.filter P
  let H (t u : DerivationTree) := (g t*g u) • nonbacktrackCollisionMatrix (Cactus.encode t) (Cactus.encode u) v
  have hs : nonbacktrackingCollisionLevel g 1 v = ∑ t ∈ g.support, ∑ u ∈ g.support, H t u :=
    (Finset.sum_coe_sort g.support (fun t => ∑ u : g.support, H t u.val)).trans
      (Finset.sum_congr rfl fun t _ => Finset.sum_coe_sort g.support (H t))
  rw [hs]
  simp only [g,H,Finsupp.support_filter,Finset.sum_filter,Finsupp.filter_apply]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : P t
  · simp only [ht,ite_true,true_and]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : P u <;> simp [hu]
  · simp [ht]

/-- Signed difference between the capped and short-only pair indicators. -/
noncomputable def firstPairMultiplier (ε : ℝ) (d : ℕ) (w : Fin (0+2) → DerivationTree) : ℝ :=
  (if cappedTree ε d (w 0) ∧ cappedTree ε d (w 1) then 1 else 0) -
    (if (w 0).cost ≤ markedTreeCutoff (ε/16) d ∧ (w 1).cost ≤ markedTreeCutoff (ε/16) d then 1 else 0)

theorem abs_firstPairMultiplier_le_one (ε : ℝ) (d : ℕ) (w : Fin (0+2) → DerivationTree) :
    |firstPairMultiplier ε d w|≤1 := by
  unfold firstPairMultiplier
  split_ifs <;> norm_num

theorem first_difference_eq_masked {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    nonbacktrackingDifference ε f v = maskedNonback f (firstPairMultiplier ε d) v := by
  let P := fun t : DerivationTree => t.cost ≤ markedTreeCutoff (ε/16) d
  have he : shortInput (markedTreeCutoff (ε/16) d) f = f.filter P := by
    ext t
    by_cases h : P t <;> simp [shortInput,P] at h ⊢
  unfold nonbacktrackingDifference firstPairMultiplier
  rw [he]
  rw [masked_pairs f (fun t u =>
    (if cappedTree ε d t ∧ cappedTree ε d u then 1 else 0) -
    (if t.cost ≤ markedTreeCutoff (ε/16) d ∧ u.cost ≤ markedTreeCutoff (ε/16) d then 1 else 0)),
    @filtered_pairs d m f (cappedTree ε d) _ v,@filtered_pairs d m f P _ v,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [sub_mul,sub_smul]

/-- The signed trace of the actual first-location nonbacktracking difference,
on its original full input support and the original Gaussian sample. -/
theorem first_nonbacktracking_trace {d m q : ℕ} (hq : 0< q) (ε : ℝ) (f : DerivationTree →₀ ℝ) :
    (∫ v : Fin m → Fin d → ℝ, let A := nonbacktrackingDifference ε f v
      ((A*A.transpose)^q).trace ∂gaussianSample d m) =
    ∑ X : SupportedOriginalWickInput f (2*q*(0+2)),
      traceWordMask (firstPairMultiplier ε d) X.trees * signedCollisionTerm d m (fun _ => false) X := by
  simp_rw [first_difference_eq_masked]
  exact masked_nonbacktracking_trace hq f _

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_nonback_geometry_deep` -/

section

/-! # Removing repeated-circle sectors from the signed first collision

On both calibrated samples, the cost of the Fourier multiplicity for
row-disjoint tree pairs is paid by sufficiently many circle coincidences.
Both word filters and every original Gaussian weight are retained. -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical ENNReal Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
  VerticalTailVariance HorizontalTasks ShortCollision
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open EllipsoidFitting.Roadmap.ShortCollision (masked_pairs)

/-- The cutoff applies to every deterministic choice of labels in the
row-separated, high-circle-repeat sector of the retained field. -/
theorem calibrated_deep_separated_tail {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      ∀ a : f.support → f.support → ℝ, (∀ t u,(a t u)^2 ≤ (f t.val*f u.val)^2) →
      ∀ P : PairRecord f d (m d) → Prop,
      (∀ z,P z → z.Separate ∧ repeatThreshold d (4*S) ≤ circleRepeats z.2.2) →
      gaussianSample d (m d) {v | 1/(d:ℝ)^3 < ‖pairSector f a P v‖} ≤ ENNReal.ofReal (1/(d:ℝ)^9) := by
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,witness_pair_columns hε hu,
    witness_cost_square_room hε hu hs fam 2500 (by norm_num),eventually_ge_atTop (9:ℕ)] with
    d ⟨hd,hm,hb,_,hv,_⟩ hcol hrow h9 S f a ha P hp
  let γ := aspect d (m d)
  have hV : orderedMass γ f ≤ 1 := by
    simpa only [orderedMass,f,γ,retainedWith,retained_leadingVariance_eq _ _ _ _ hb] using hv
  have hR : 625*(2*(S:ℝ))^2 ≤ (m d:ℝ) := by
    change 2500*(S:ℝ)^2 ≤ (m d:ℝ) at hrow
    linarith only [hrow]
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hC : (4*(S:ℝ)+1)^2 ≤ d := hcol.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1/2:ℝ)≤1))
  have hsize : ∀ t ∈ f.support,t.cost ≤ S := fun t ht => retained_support_cost _ _ _ _ _ ht
  have hproper : ∀ t ∈ f.support,Cactus.Proper t := retained_support_proper _ _ _ _ hb
  have hsum := deep_self_energy_normalized hd (hd.trans_le hm) (γ:=γ) (by dsimp [γ,aspect]; positivity)
    (by dsimp [γ,aspect]; ring) f hproper hsize hV hR hC a ha (fun t u L => P ⟨t,u,L⟩)
    (fun t u L h => (hp ⟨t,u,L⟩ h).2)
  have hE := (pairSector_frobenius_le f hproper hsize a P (fun z hz => (hp z hz).1)).trans
    ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans (pay_repeats h9 (sq_nonneg _) hcol))
  apply (pairSector_tail_of_energy f a P (by positivity : (0:ℝ)<1/(d:ℝ)^3) hE).trans
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))

/-- Original capped-minus-short amplitude of an ordered tree pair. -/
noncomputable def terminalAmplitude {d : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (t u : f.support) : ℝ :=
  firstPairMultiplier ε d ![t.val,u.val] * (f t.val*f u.val)

/-- The original label predicate at the first nonbacktracking location. -/
def terminalNonback {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) : Prop :=
  ¬z.2.2.Fresh ∧ ¬z.2.2.Backtracks

private theorem terminalAmplitude_sq {d : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (t u : f.support) :
    (terminalAmplitude (d:=d) ε f t u)^2 ≤ (f t.val*f u.val)^2 := by
  rw [terminalAmplitude,mul_pow]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_firstPairMultiplier_le_one ε d ![t.val,u.val]) 2
  rw [sq_abs,one_pow] at h
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (sq_nonneg (f t.val*f u.val))

private theorem first_difference_eq_sector {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    nonbacktrackingDifference ε f v = pairSector f (terminalAmplitude (d:=d) ε f) terminalNonback v := by
  let coef (t u : DerivationTree) := (if cappedTree ε d t ∧ cappedTree ε d u then 1 else 0:ℝ) -
    (if t.cost ≤ markedTreeCutoff (ε/16) d ∧ u.cost ≤ markedTreeCutoff (ε/16) d then 1 else 0)
  rw [first_difference_eq_masked]
  change maskedNonback (n:=0) f (fun w => coef (w 0) (w 1)) v = _
  rw [masked_pairs f coef]
  ext i j
  simp only [pairSector,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_sigma]
  rw [←Finset.sum_coe_sort f.support]
  apply Finset.sum_congr rfl
  intro t _
  rw [←Finset.sum_coe_sort f.support]
  apply Finset.sum_congr rfl
  intro u _
  rw [nonbacktrackCollisionMatrix,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L _
  have ha : terminalAmplitude (d:=d) ε f t u=coef t.val u.val*(f t.val*f u.val) := by rfl
  rw [ha]
  by_cases hL : ¬L.Fresh ∧ ¬L.Backtracks <;>
    by_cases hIJ : L.leftCircle (Cactus.encode t.val).toShape.left=i ∧ L.rightCircle (Cactus.encode u.val).toShape.right=j <;>
    simp [terminalNonback,PairRecord.source,PairRecord.target,hL,PairLabeling.entryWeight]

/-- The labels discarded from the original capped-minus-short signed
matrix. All repetitions are counted beyond the mandatory glued column. -/
def deepSeparated {d m : ℕ} (S : ℕ) {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) : Prop :=
  z.Separate ∧ repeatThreshold d (4*S) ≤ circleRepeats z.2.2

/-- Complementary field after removing the high-repeat labels. -/
noncomputable def remainingSeparated {d m : ℕ} (ε : ℝ) (S : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  pairSector f (terminalAmplitude (d:=d) ε f) (fun z => terminalNonback z ∧ ¬deepSeparated S z) v

theorem first_difference_sub_remaining {d m : ℕ} (ε : ℝ) (S : ℕ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    nonbacktrackingDifference ε f v-remainingSeparated ε S f v =
      pairSector f (terminalAmplitude (d:=d) ε f) (fun z => terminalNonback z ∧ deepSeparated S z) v := by
  rw [first_difference_eq_sector,remainingSeparated]
  ext i j
  simp only [pairSector,Matrix.sub_apply,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hdeep : deepSeparated S z <;> simp [hdeep]

/-- On either calibrated witness, deleting this explicit part of the
nonbacktracking difference costs operator norm at most `d^{-3}` outside
an event of measure at most `d^{-9}`. -/
theorem calibrated_first_deep_remainder {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | 1/(d:ℝ)^3 <
        ‖nonbacktrackingDifference ε f v-remainingSeparated ε S f v‖} ≤ ENNReal.ofReal (1/(d:ℝ)^9) := by
  filter_upwards [calibrated_deep_separated_tail hε hu hs fam] with d h S f
  simp_rw [first_difference_sub_remaining]
  exact h _ (terminalAmplitude_sq ε f) _ fun _ hz => hz.2

end EllipsoidFitting.Roadmap.FirstFluctuation

end
