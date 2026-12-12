import roadmap.critical_glue_row_structure_average
import roadmap.critical_glue_full_sum
import roadmap.critical_glue_kernel_cost_energy
import roadmap.critical_nonback_geometry_contracted
import roadmap.critical_glue_root_cost_tail
import roadmap.critical_glue_index
import roadmap.critical_glue_fiber_unit_tail
import roadmap.critical_glue

/-!
# Critical glue full operator

This module collects the following parts, each in its own section:

- `critical_glue_polynomial_cost_tail`: Polynomial-cost operator tails from the doubly cleaned second moment
- `critical_glue_one_polynomial`: Sum of one-shared-row contracted fields through a polynomial cost cutoff
- `critical_glue_row_structure_projection`: Projected column and row averaging at a fixed total cost
- `critical_glue_single_log_sum`: Summing the actual one-shared-row contracted fields over logarithmic costs
- `critical_glue_single_log`: Unconditional operator estimate for a logarithmic range of the contracted root field
- `critical_nonback_four_fields`: Four explicit first-location estimates for the low-level task
- `critical_glue_first_polynomial_fields`: Three explicit survivor fields for the first semicircle collision
- `critical_glue_full_operator`: The full one-shared-row contracted matrix at the first-location radius
-/

/-! ## `critical_glue_polynomial_cost_tail` -/

section

/-! # Polynomial-cost operator tails from the doubly cleaned second moment

The exact column and row averages give a squared factor (128 R³)².
At total cost R ≤ d^ξ this fits in an arbitrarily small exponent slack.
-/

open MeasureTheory Filter Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
  GaussianPairCollisionProbability
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

private theorem twoCost_columns_invariant {d m : ℕ} {f : DerivationTree →₀ ℝ} (R : ℕ) :
    columnInvariant (twoRowCost (d:=d) (m:=m) (f:=f) R) := by
  intro e z
  exact and_congr (terminal_glue_mask_invariant (·=2) e z) Iff.rfl

private theorem power_cost_rate {d R e : ℕ} {δ η C : ℝ} (hd : (1:ℝ)≤ d) (hδ : δ≤η/100)
    (hC : (128:ℝ)^2*C≤(d:ℝ)^δ) (hR : (R:ℝ)≤(d:ℝ)^δ) (hη : 0<η) :
    ((128*(R:ℝ)^3)^2*(C*(d:ℝ)^δ/(d:ℝ)^(e+1)))/((d:ℝ)^(-(1/2:ℝ)+η/2))^2 ≤ (d:ℝ)^(-(e:ℝ)-η/4) := by
  have hd0 := zero_lt_one.trans_le hd
  rw [div_le_iff₀ (sq_pos_of_pos (Real.rpow_pos_of_pos hd0 _)),←mul_div_assoc,div_le_iff₀ (pow_pos hd0 _)]
  have he : (d:ℝ)^(-(e:ℝ)-η/4)*((d:ℝ)^(-(1/2:ℝ)+η/2))^2*(d:ℝ)^(e+1)=(d:ℝ)^(3*η/4) := by
    rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_natCast (d:ℝ) (e+1),←Real.rpow_add hd0,←Real.rpow_add hd0]
    congr 1
    push_cast
    ring
  rw [he]
  have h6 : (R:ℝ)^6≤(d:ℝ)^(δ*6) := by
    rw [show δ*6=δ*((6:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast hd0.le]
    exact pow_le_pow_left₀ (Nat.cast_nonneg R) hR 6
  calc
    _ = ((128:ℝ)^2*C)*(R:ℝ)^6*(d:ℝ)^δ := by ring
    _ ≤ (d:ℝ)^δ*(d:ℝ)^(δ*6)*(d:ℝ)^δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hC h6 (by positivity) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [←Real.rpow_add hd0,←Real.rpow_add hd0]
      apply Real.rpow_le_rpow_of_exponent_le hd
      linarith only [hδ,hη]

/-- Every fixed-cost, row- and column-invariant mask inherits a polynomial
operator tail from its row-pinned cost energy. -/
theorem calibrated_fixed_cost_operator_tail {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hη : 0<η)
    {H e c : ℕ} (hH : 1≤ H) (hK : CalibratedKernelCostEnergy hε hu m b H 0 e c) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (a : f.support → f.support → ℝ) (R : ℕ) (P : PairRecord f d (m d) → Prop),
      (∀t u,(a t u)^2≤(f t.val*f u.val)^2) → columnInvariant P → rowInvariant P →
      (∀z,P z → glueOverlap z ∧ rowRepeats z.2.2=H ∧ z.1.val.cost+z.2.1.val.cost=R) →
      1≤ R → (R:ℝ)≤(d:ℝ)^(min (η/100) (1/100:ℝ)) →
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η/2)<‖glueSector f a P 0 v‖} ≤ ENNReal.ofReal ((d:ℝ)^(-(e:ℝ)-η/4)) := by
  let δ := min (η/100) (1/100:ℝ)
  have hδ : 0<δ := lt_min (by positivity) (by norm_num)
  obtain ⟨C,hC,hE⟩ := calibrated_double_clean_energy hε hu fam hδ ((min_le_right _ _).trans (by norm_num)) hK
  have hbig := ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((128:ℝ)^2*C)
  filter_upwards [hE,hbig,witness_contact_sample_lower hε hu fam,eventually_ge_atTop (8:ℕ)]
    with d hab hc hmd hd f a R P ha hcol hrow hp hr hR
  have h8 : (8:ℝ)≤ d := by exact_mod_cast hd
  have h1 : (1:ℝ)≤ d := by linarith only [h8]
  have h0 := zero_lt_one.trans_le h1
  have hfit : 2*R≤ d := by
    have hs : (R:ℝ)≤ Real.sqrt (d:ℝ) := hR.trans (by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h1 ((min_le_right _ _).trans (by norm_num)))
    have h4 : 2≤ Real.sqrt (d:ℝ) := (Real.le_sqrt (by norm_num) h0.le).mpr (by linarith only [h8])
    have hsq := Real.sq_sqrt h0.le
    have hprod := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg d)
    exact_mod_cast (show 2*(R:ℝ)≤ d by nlinarith only [hprod,hsq,hs])
  have hm : R≤ m d := by
    have hh : (d:ℝ)≤ (m d:ℝ) := by nlinarith only [hmd,mul_le_mul_of_nonneg_right h8 h0.le]
    exact (show R≤ d by omega).trans (by exact_mod_cast hh)
  have he := glue_full_mean_square_of_double_blocks f a P R H hp hr hH hfit hm
    (C*(d:ℝ)^δ/(d:ℝ)^(e+1)) (fun I J hI hJ => hab a P I J ha hcol hrow
      (fun z hz => ⟨(hp z hz).1,(hp z hz).2.1.ge⟩)
      (hI ▸ Nat.le_add_left 2 _) (Finset.card_pos.mp (hJ ▸ (Nat.zero_lt_succ _))))
  apply (nonnegative_moment_tail_le (gaussianSample d (m d)) _ (fun _ => norm_nonneg _) 2
    (glueSector_norm_sq_integrable ..) _ _ (Real.rpow_pos_of_pos h0 _) he).trans
  exact ENNReal.ofReal_le_ofReal (power_cost_rate h1 (min_le_left _ _) hc hR hη)

/-- Inverse-square failure, with slack, for the actual two-shared-row
contracted field at every cost up to a positive dimension power. -/
theorem calibrated_two_row_power_cost_tail {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hη : 0<η) :
    TwoRowPowerCostTail hε hu m b η (min (η/100) (1/100:ℝ)) := by
  filter_upwards [calibrated_fixed_cost_operator_tail hε hu fam hη (by decide)
    (calibrated_contracted_two_kernel_cost_energy hε hu hs fam)] with d hd f R hR hmax
  simpa only [Nat.cast_ofNat] using hd _ R (twoRowCost R) (terminalAmplitude_sq ε f) (twoCost_columns_invariant R)
    (twoRowCost_rows_invariant R) (fun _ hz => ⟨hz.1.2.1,hz.1.2.2,hz.2⟩) hR hmax

/-- Vanishing failure for the actual one-shared-row field on the same
polynomial cost window. -/
theorem calibrated_one_row_power_cost_tail {ε η : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hη : 0<η) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀R : ℕ,1≤ R → (R:ℝ)≤(d:ℝ)^(min (η/100) (1/100:ℝ)) →
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η/2)<
        ‖glueSector f (terminalAmplitude (d:=d) ε f) (singleRootCost R) 0 v‖} ≤ ENNReal.ofReal ((d:ℝ)^(-η/4)) := by
  filter_upwards [calibrated_fixed_cost_operator_tail hε hu fam hη (by decide)
    (calibrated_contracted_one_kernel_cost_energy hε hu hs fam)] with d hd f R hR hmax
  simpa only [Nat.cast_zero,neg_zero,zero_sub,neg_div] using hd _ R (singleRootCost R) (terminalAmplitude_sq ε f)
    (singleRootCost_invariant R) (singleRootCost_rows_invariant R) (fun _ hz => ⟨hz.1.2.1,hz.1.2.2,hz.2⟩) hR hmax

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_one_polynomial` -/

section

/-! # Sum of one-shared-row contracted fields through a polynomial cost cutoff

A single good event controls every subset of the admissible costs. The loss
from the finite union leaves an explicit vanishing power of the dimension.
-/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

def oneRowPowerPart {d m : ℕ} {f : DerivationTree →₀ ℝ} (ξ : ℝ) (keep : ℕ → Prop) (z : PairRecord f d m) : Prop :=
  (terminalNonback z ∧ glueOverlap z ∧ rowRepeats z.2.2=1) ∧ keep (z.1.val.cost+z.2.1.val.cost) ∧ twoRowPowerFits ξ z

theorem one_row_power_sum {d m : ℕ} {f : DerivationTree →₀ ℝ} (ξ : ℝ) (keep : ℕ → Prop)
    (a : f.support → f.support → ℝ) (v : Fin m → Fin d → ℝ) :
    let I := (Finset.Icc 1 ⌊(d:ℝ)^ξ⌋₊).filter keep
    glueSector f a (oneRowPowerPart ξ keep) 0 v = ∑ R∈I,glueSector f a (singleRootCost R) 0 v := by
  intro I
  ext i j
  simp only [glueSector,Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  let R := z.1.val.cost+z.2.1.val.cost
  have hR : 1≤ R := z.1.val.cost_pos.trans_le (Nat.le_add_right _ _)
  have hm : R∈I ↔ keep R ∧ twoRowPowerFits ξ z := by
    simp only [I,Finset.mem_filter,Finset.mem_Icc,Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg d) ξ),hR,true_and,twoRowPowerFits,R,and_comm]
  by_cases h : oneRowPowerPart ξ keep z ∧ z.source=i ∧ z.target=j
  · rw [ite_eq_left h,Finset.sum_eq_single_of_mem R (hm.mpr h.1.2)]
    · exact (ite_eq_left ⟨⟨h.1.1,rfl⟩,h.2⟩).symm
    · exact fun n _ hn => ite_eq_right (fun ht => hn ht.1.2.symm)
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro n hn
    apply ite_eq_right
    rintro ⟨⟨hp,he⟩,hpins⟩
    have heR : R=n := he
    exact h ⟨⟨hp,hm.mp (heR ▸ hn)⟩,hpins⟩

/-- The same Gaussian good event works for all choices of retained costs,
including choices depending on the observed sample. -/
theorem calibrated_one_row_polynomial_uniform_tail {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0<η) (hL : 0< L) (hB : 0< B) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | ∃keep : ℕ → Prop,(d:ℝ)^(-(1/2:ℝ)+η)/L <
        ‖glueSector f (terminalAmplitude (d:=d) ε f) (oneRowPowerPart (min (η/100) (1/100:ℝ)) keep) 0 v‖} ≤
        ENNReal.ofReal (1/(B*(d:ℝ)^(η/8))) := by
  let ξ := min (η/100) (1/100:ℝ)
  have hξ : ξ≤η/100 := min_le_left ..
  have h₁ : 0<η/2-ξ := by linarith only [hξ,hη]
  have h₂ : 0<η/4-ξ-η/8 := by linarith only [hξ,hη]
  have ht (x : ℝ) (hx : 0< x) := (tendsto_rpow_atTop hx).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [calibrated_one_row_power_cost_tail hε hu hs fam hη,
    (ht _ h₁).eventually_ge_atTop L,(ht _ h₂).eventually_ge_atTop B,eventually_ge_atTop (1:ℕ)]
    with d hc hrad hprob hd1 f
  let I := Finset.Icc 1 ⌊(d:ℝ)^ξ⌋₊
  let a := terminalAmplitude (d:=d) ε f
  let M := fun R => glueSector (d:=d) (m:=m d) f a (singleRootCost R) 0
  let r := (d:ℝ)^(-(1/2:ℝ)+η/2)
  let p := (d:ℝ)^(-η/4)
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd1
  have hcard : (I.card:ℝ)≤(d:ℝ)^ξ := by
    simpa only [I,Nat.card_Icc,Nat.add_sub_cancel] using Nat.floor_le (Real.rpow_nonneg hd0.le ξ)
  have hr : (I.card:ℝ)*r≤(d:ℝ)^(-(1/2:ℝ)+η)/L := by
    apply (le_div_iff₀ hL).mpr
    have h := mul_le_mul (mul_le_mul_of_nonneg_right hcard (show 0≤ r by dsimp [r]; positivity))
      (show L≤(d:ℝ)^(η/2-ξ) from hrad) hL.le (show 0≤(d:ℝ)^ξ*r by dsimp [r]; positivity)
    apply h.trans_eq
    dsimp only [r]
    rw [←Real.rpow_add hd0,←Real.rpow_add hd0]
    congr 1
    ring
  have hp : (I.card:ℝ)*p≤1/(B*(d:ℝ)^(η/8)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hcard (show 0≤ p by dsimp [p]; positivity))
      (mul_le_mul_of_nonneg_right (show B≤(d:ℝ)^(η/4-ξ-η/8) from hprob) (Real.rpow_nonneg hd0.le _))
      (by positivity) (show 0≤(d:ℝ)^ξ*p by dsimp [p]; positivity)).trans_eq
    dsimp only [p]
    rw [←Real.rpow_add hd0,←Real.rpow_add hd0,←Real.rpow_add hd0,
      show ξ+-η/4+(η/4-ξ-η/8+η/8)=0 by ring,Real.rpow_zero]
  let E := fun R => {v | r<‖M R v‖}
  have hE (R) (hR : R∈I) : gaussianSample d (m d) (E R)≤ ENNReal.ofReal p := by
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hR
    exact hc R hl ((Nat.le_floor_iff (by positivity)).mp hr)
  apply (measure_mono (t:=⋃R∈I,E R) ?_).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hE).trans ?_))
  · rintro v ⟨keep,hv⟩
    by_contra hn
    have hn' (R) (hR : R∈I) : ‖M R v‖≤ r :=
      le_of_not_gt fun h => hn (Set.mem_iUnion.mpr ⟨R,Set.mem_iUnion.mpr ⟨hR,h⟩⟩)
    rw [one_row_power_sum] at hv
    let J := I.filter keep
    have hsum := (norm_sum_le J (fun R => M R v)).trans (Finset.sum_le_sum (fun R h => hn' R (Finset.mem_filter.mp h).1))
    rw [Finset.sum_const,nsmul_eq_mul] at hsum
    have hcard' : (J.card:ℝ)≤ I.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset (s:=I) keep)
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge (hsum.trans ((mul_le_mul_of_nonneg_right hcard' (Real.rpow_nonneg hd0.le _)).trans hr))
  · rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg hd0.le _),Finset.sum_const,nsmul_eq_mul]
    exact ENNReal.ofReal_le_ofReal hp

theorem calibrated_one_row_polynomial_tail {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0<η) (hL : 0< L) (hB : 0< B) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ keep : ℕ → Prop,gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L <
        ‖glueSector f (terminalAmplitude (d:=d) ε f) (oneRowPowerPart (min (η/100) (1/100:ℝ)) keep) 0 v‖} ≤
        ENNReal.ofReal (1/(B*(d:ℝ)^(η/8))) := by
  filter_upwards [calibrated_one_row_polynomial_uniform_tail hε hu hs fam hη hL hB] with d hd f keep
  apply le_trans ?_ hd
  exact measure_mono (fun _ h => ⟨keep,h⟩)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_row_structure_projection` -/

section

/-! # Projected column and row averaging at a fixed total cost

The number of column blocks covering a prescribed endpoint gives one
additional power of total cost in the doubly averaged second moment.
-/

open MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open private reconstruction_integral from roadmap.critical_glue_row_structure_average
variable {d m : ℕ}

theorem glue_full_mean_square_projected (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (R g : ℕ)
    (hP : ∀z,P z → glueOverlap z ∧ rowRepeats z.2.2=g ∧ z.1.val.cost+z.2.1.val.cost=R)
    (hR : 1≤ R) (hg : 1≤ g) (hfitD : 2*R≤ d) (hfitM : R≤ m) (E : ℝ)
    (hE : ∀ (I : Finset (Fin d)) (J : Finset (Fin m)),I.card=glueBlockSize d R → J.card=glueRowBlockSize m R →
      (∫v,‖cleanGlueBlockField f a (fun z => P z ∧ cleanGlueRows J z) I v‖^2 ∂gaussianSample d m)≤ E) :
    (∫v,‖glueSector f a P 0 v‖^2 ∂gaussianSample d m)≤32768*(R:ℝ)^5*E := by
  let k := glueRowBlockSize m R
  let S := (Finset.univ : Finset (Fin m)).powersetCard k
  have hk : 1≤ k := Nat.le_add_left 1 _
  have hkm : k≤ m := by
    change (m-1)/(2*R)+1≤ m
    have := Nat.div_le_self (m-1) (2*R)
    omega
  have hcard : S.card=m.choose k := by simp [S]
  let A := fun (J : Finset (Fin m)) v => glueSector f a (fun z => P z ∧ cleanGlueRows J z) 0 v
  have he (J) (hJ : J∈S) : (∫v,‖A J v‖^2 ∂gaussianSample d m)≤2048*(R:ℝ)^3*E := by
    exact clean_glue_column_mean_square f a (fun z => P z ∧ cleanGlueRows J z) R
      (fun z h => ⟨(hP z h.1).1,(hP z h.1).2.2⟩) hR hfitD E
      (fun I hI => hE I J hI (Finset.mem_powersetCard.mp hJ).2)
  have hh := reconstruction_integral (gaussianSample d m) S (Finset.card_pos.mp (hcard ▸ Nat.choose_pos hkm))
    (glueSector f a P 0) A ((m-(R-g)).choose (k-1)) (4*R) (2048*(R:ℝ)^3*E)
    (clean_row_blocks_sum f a P R g k (fun z h => (hP z h).2) hk 0)
    (hcard ▸ clean_row_sampling_loss m R g hR hg hfitM) (fun J _ => glueSector_norm_sq_integrable ..) he
  exact hh.trans_eq (by push_cast;ring)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_single_log_sum` -/

section

/-! # Summing the actual one-shared-row contracted fields over logarithmic costs -/

open MeasureTheory Filter Topology Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof

private theorem costs_eventually_small (α ξ : ℝ) (hα : 0<α) (hξ : 0<ξ) (q : ℕ) (hq : 0< q) :
    ∀ᶠ d : ℕ in atTop, ∀ R : ℕ, (64*(q:ℝ))^(4*R)≤(d:ℝ)^α → (R:ℝ)≤(d:ℝ)^ξ := by
  have hlog : 0< Real.log 2 := Real.log_pos (by norm_num)
  have ht := ((isLittleO_log_rpow_atTop hξ).comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).bound
    (div_pos hlog hα)
  filter_upwards [ht,eventually_ge_atTop (1:ℕ)] with d h d₁ R hR
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast d₁
  have hd0 := zero_lt_one.trans_le hd1
  have hq' : (1:ℝ)≤ q := by exact_mod_cast hq
  have hsmall : (2:ℝ)^R≤(d:ℝ)^α :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ)≤64*q) R).trans
      ((pow_le_pow_right₀ (by linarith) (by omega : R≤4*R)).trans hR)
  have he := Real.log_le_log (by positivity) hsmall
  rw [Real.log_pow,Real.log_rpow hd0] at he
  have hh : Real.log d≤(Real.log 2/α)*(d:ℝ)^ξ := by
    simpa only [Function.comp_apply,Real.norm_of_nonneg (Real.log_nonneg hd1),
      Real.norm_of_nonneg (Real.rpow_nonneg hd0.le _)] using h
  apply le_of_mul_le_mul_right (a:=Real.log 2) _ hlog
  calc (R:ℝ)*Real.log 2 ≤ α*Real.log d := he
       _ ≤ α*((Real.log 2/α)*(d:ℝ)^ξ) := mul_le_mul_of_nonneg_left hh hα.le
       _ = _ := by field_simp

private theorem single_root_sum {d m q : ℕ} {f : DerivationTree →₀ ℝ} (α ξ ε : ℝ)
    (hbound : ∀R : ℕ,(64*(q:ℝ))^(4*R)≤(d:ℝ)^α → (R:ℝ)≤(d:ℝ)^ξ) (v : Fin m → Fin d → ℝ) :
    let I := (Finset.Icc 1 ⌊(d:ℝ)^ξ⌋₊).filter (fun R => (64*(q:ℝ))^(4*R)≤(d:ℝ)^α)
    let a := terminalAmplitude (d:=d) ε f
    glueSector f a (fun z => (terminalNonback z ∧ glueOverlap z ∧ rowRepeats z.2.2=1) ∧ glueCostFits q α z) 0 v =
      ∑ R∈I,glueSector f a (singleRootCost R) 0 v := by
  intro I a
  ext i j
  simp only [glueSector,Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  let R := z.1.val.cost+z.2.1.val.cost
  have hR : 1≤ R := (z.1.val.cost_pos).trans_le (Nat.le_add_right _ _)
  have hm : R∈I ↔ glueCostFits q α z := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hR,?_⟩,h⟩⟩
    exact Nat.le_floor (hbound R h)
  by_cases H : ((terminalNonback z ∧ glueOverlap z ∧ rowRepeats z.2.2=1) ∧ glueCostFits q α z) ∧ z.source=i ∧ z.target=j
  · rw [ite_eq_left H,Finset.sum_eq_single_of_mem R (hm.mpr H.1.2)]
    · exact (ite_eq_left ⟨⟨H.1.1,rfl⟩,H.2⟩).symm
    · exact fun n _ hn => ite_eq_right (fun h => hn h.1.2.symm)
  · rw [ite_eq_right H]
    symm
    apply Finset.sum_eq_zero
    intro n hn
    apply ite_eq_right
    rintro ⟨⟨hp,he⟩,he'⟩
    have heR : R=n := he
    exact H ⟨⟨hp,hm.mp (heR ▸ hn)⟩,he'⟩

private theorem block_price {d : ℕ} {θ C B : ℝ} (hd : 1≤ d) (hθ : 0<θ) (hC : 0≤ C) (hB : 0< B)
    (hbig : (C+1)*B≤(d:ℝ)) :
    (C/(d:ℝ)^5+(d:ℝ)^5*(d:ℝ)^(-(12:ℝ)))/((d:ℝ)^(-(1/2:ℝ)+θ)) ≤ 1/(B*(d:ℝ)^3) := by
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hden : (d:ℝ)⁻¹≤(d:ℝ)^(-(1/2:ℝ)+θ) := by
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
  have hneg : (d:ℝ)^5*(d:ℝ)^(-(12:ℝ))≤1/(d:ℝ)^5 := by
    rw [Real.rpow_neg hd0.le,Real.rpow_ofNat]
    field_simp
    exact one_le_pow₀ hd1
  apply (div_le_div₀ (by positivity : 0≤(C+1)/(d:ℝ)^5)
    ((add_le_add (le_refl (C/(d:ℝ)^5)) hneg).trans_eq (by ring)) (inv_pos.mpr hd0) hden).trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  field_simp
  exact hbig

abbrev SingleRootBlockLog {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ)
    (q : ℕ) (θ : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
    ∀ R : ℕ, (8*(q:ℝ))^(4*R)≤(d:ℝ)^θ → ∀ I : Finset (Fin d), 2≤ I.card →
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+θ) <
        ‖(glueSector f (terminalAmplitude (d:=d) ε f) (fun z => singleRootCost R z ∧ cleanGlueBlock I 0 z) 0 v).submatrix
          (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)‖} ≤ ENNReal.ofReal ((d:ℝ)^(-(12:ℝ)))

theorem single_root_log_of_blocks {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hη : 0<η) (hL : 0< L) (hB : 0< B)
    {q : ℕ} (hq : 0< q) (hblock : SingleRootBlockLog hε hu m b q (3*η/4)) :
    let α := 3*η/4
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L <
        ‖glueSector f (terminalAmplitude (d:=d) ε f)
          (fun z => (terminalNonback z ∧ glueOverlap z ∧ rowRepeats z.2.2=1) ∧ glueCostFits q α z) 0 v‖} ≤
        ENNReal.ofReal (1/(B*(d:ℝ)^2)) := by
  intro α
  let θ := 3*η/4
  let ξ := min (η/32) (1/8:ℝ)
  have hθ : 0<θ := by dsimp [θ]; positivity
  have hξ : 0<ξ := lt_min (by positivity) (by norm_num)
  have hξ₁ : ξ≤η/32 := min_le_left _ _
  have hξ₂ : ξ≤1/8 := min_le_right _ _
  obtain ⟨C,hC,htr⟩ := calibrated_single_root_of_block_tails hε hu hs fam
  have ht (x : ℝ) (hx : 0< x) := (tendsto_rpow_atTop hx).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [htr,hblock,eventually_ge_atTop (1:ℕ),tendsto_natCast_atTop_atTop.eventually_ge_atTop ((C+1)*B),
    costs_eventually_small α ξ hθ hξ q hq,(ht (1-ξ) (by linarith)).eventually_ge_atTop 2,
    (ht (η-θ-3*ξ) (by dsimp only [θ]; linarith)).eventually_ge_atTop (64*L)] with d htr hbloc hd hbig hbound hfit hroom f
  let a := terminalAmplitude (d:=d) ε f
  let I := (Finset.Icc 1 ⌊(d:ℝ)^ξ⌋₊).filter (fun R => (64*(q:ℝ))^(4*R)≤(d:ℝ)^α)
  let r := (d:ℝ)^(-(1/2:ℝ)+θ)
  let M R := glueSector (m:=m d) (d:=d) f a (singleRootCost R) 0
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hpow : 2*(d:ℝ)^ξ≤(d:ℝ) := by
    calc _ ≤ (d:ℝ)^(1-ξ)*(d:ℝ)^ξ := mul_le_mul_of_nonneg_right hfit (by positivity)
         _ = _ := by rw [←Real.rpow_add hd0]; simp
  have hcard : (I.card:ℝ)≤(d:ℝ)^ξ := by
    have hh := Finset.card_le_card (Finset.filter_subset (s:=Finset.Icc 1 ⌊(d:ℝ)^ξ⌋₊) (fun R => (64*(q:ℝ))^(4*R)≤(d:ℝ)^α))
    have hi : I.card≤⌊(d:ℝ)^ξ⌋₊ := by simpa only [Nat.card_Icc,Nat.add_sub_cancel] using hh
    exact (show (I.card:ℝ)≤⌊(d:ℝ)^ξ⌋₊ by exact_mod_cast hi).trans (Nat.floor_le (by positivity))
  have hR R (h : R∈I) : (R:ℝ)≤(d:ℝ)^ξ := hbound R (Finset.mem_filter.mp h).2
  let E (R : ℕ) : Set (Fin (m d) → Fin d → ℝ) := {v : Fin (m d) → Fin d → ℝ | 64*(R:ℝ)^2*r<‖M R v‖}
  have htail R (h : R∈I) : gaussianSample d (m d) (E R)≤ ENNReal.ofReal (1/(B*(d:ℝ)^3)) := by
    have hR₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
    have hR₂ : 2*R≤ d := by exact_mod_cast (show 2*(R:ℝ)≤ d by linarith only [hR R h,hpow])
    apply (htr R hR₁ hR₂ r ((d:ℝ)^5) ((d:ℝ)^(-(12:ℝ))) (by dsimp [r]; positivity) (by positivity) (by positivity) ?_).trans
      (ENNReal.ofReal_le_ofReal (block_price hd hθ hC hB hbig))
    intro J hJ
    have hsmall : (8*(q:ℝ))^(4*R)≤(d:ℝ)^θ :=
      (pow_le_pow_left₀ (by positivity) (by nlinarith only [Nat.cast_nonneg (α:=ℝ) q] : 8*(q:ℝ)≤64*q) _).trans
        (Finset.mem_filter.mp h).2
    have hl : 2≤ J.card := hJ ▸ (Nat.le_add_left 2 _ : 2≤ glueBlockSize d R)
    have hh := hbloc R hsmall J hl
    generalize glueBlockSize d R = k at hJ ⊢
    subst k
    exact hh
  have hsum : (∑ R∈I,64*(R:ℝ)^2*r)≤(d:ℝ)^(-(1/2:ℝ)+η)/L := by
    apply (Finset.sum_le_sum (fun R h => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (hR R h) 2) (by norm_num : (0:ℝ)≤64)) (by dsimp [r]; positivity))).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hcard (by dsimp [r]; positivity)).trans
    apply (le_div_iff₀ hL).mpr
    have he : (d:ℝ)^ξ*((d:ℝ)^ξ)^2*r*(d:ℝ)^(η-θ-3*ξ)=(d:ℝ)^(-(1/2:ℝ)+η) := by
      dsimp only [r]
      rw [←Real.rpow_mul_natCast hd0.le,←Real.rpow_add hd0,←Real.rpow_add hd0,←Real.rpow_add hd0]
      congr 1
      push_cast
      ring
    rw [←he]
    nlinarith only [mul_le_mul_of_nonneg_left (show 64*L≤(d:ℝ)^(η-θ-3*ξ) from hroom)
      (by dsimp [r]; positivity : 0≤(d:ℝ)^ξ*((d:ℝ)^ξ)^2*r)]
  apply (measure_mono (t:=⋃ R∈I,E R) ?_).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum htail).trans ?_))
  · intro v hv
    by_contra hn
    have hg R (h : R∈I) : ‖M R v‖≤64*(R:ℝ)^2*r := le_of_not_gt (fun hp => hn
      (Set.mem_iUnion.mpr ⟨R,Set.mem_iUnion.mpr ⟨h,hp⟩⟩))
    have hv' := (norm_sum_le (s:=I) (f:=fun R => M R v)).trans ((Finset.sum_le_sum hg).trans hsum)
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge ((single_root_sum (f:=f) α ξ ε hbound v) ▸ hv')
  · rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    have hi : (I.card:ℝ)≤ d := by linarith only [hpow,hcard,Real.rpow_nonneg hd0.le ξ]
    exact (mul_le_mul_of_nonneg_right hi (by positivity : 0≤1/(B*(d:ℝ)^3))).trans_eq (by field_simp)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_single_log` -/

section

/-! # Unconditional operator estimate for a logarithmic range of the contracted root field -/

open Filter MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

/-- The prescribed moment order makes the logarithmic range explicit.
The signed terminal field is evaluated on the full original Gaussian sample. -/
theorem calibrated_single_root_log_tail_of_order {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0<η) (hL : 0< L) (hB : 0< B) (q : ℕ) (hq : 16/((3*η/4)/8)<(q:ℝ)) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L <
        ‖glueSector f (terminalAmplitude (d:=d) ε f)
          (fun z => (terminalNonback z ∧ glueOverlap z ∧ rowRepeats z.2.2=1) ∧ glueCostFits q (3*η/4) z) 0 v‖} ≤
        ENNReal.ofReal (1/(B*(d:ℝ)^2)) := by
  have hq0 : 0< q := by exact_mod_cast lt_trans (by positivity : (0:ℝ)<16/((3*η/4)/8)) hq
  apply single_root_log_of_blocks hε hu hs fam hη hL hB hq0
  have H := calibrated_glue_cost_clean_block_tail_of_order hε hu hs fam (3*η/4) 12 (by positivity) (by norm_num) q
    (by simpa only [show (12+4:ℝ)=16 by norm_num] using hq)
  filter_upwards [H] with d h f R hR I hI
  exact h _ (terminalAmplitude_sq ε f) R hR (singleRootCost R) (singleRootCost_invariant R)
    (fun z hz => ⟨hz.1.2.1,hz.2⟩) I hI

theorem calibrated_single_root_log_tail {ε η L B : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hη : 0<η) (hL : 0< L) (hB : 0< B) :
    ∃ q : ℕ, 0< q ∧ ∃ α : ℝ, 0<α ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/L <
        ‖glueSector f (terminalAmplitude (d:=d) ε f)
          (fun z => (terminalNonback z ∧ glueOverlap z ∧ rowRepeats z.2.2=1) ∧ glueCostFits q α z) 0 v‖} ≤
        ENNReal.ofReal (1/(B*(d:ℝ)^2)) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (16/((3*η/4)/8))
  have hp : 0< q := by exact_mod_cast lt_trans (by positivity : (0:ℝ)<16/((3*η/4)/8)) hq
  exact ⟨q,hp,3*η/4,by positivity,calibrated_single_root_log_tail_of_order hε hu hs fam hη hL hB q hq⟩

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_nonback_four_fields` -/

section

/-! # Four explicit first-location estimates for the low-level task

The first field ranges over the seven disjoint-cell contact classes. The
second has overlapping Gaussian cells and a shared column beyond the glue.
The last two are the uncontracted and contracted branches at a solitary
shared glue cell, with the erased column summed out in the fourth field. -/

open Filter MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof HorizontalTasks

noncomputable def firstContactFields {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Fin 4 → Mat d :=
  let a := terminalAmplitude (d:=d) ε f
  ![pairSector f a (fun z => terminalNonback z ∧ cellsDisjoint z.2.2 ∧ ¬paidContacts z) v,
    pairSector f a (fun z => terminalNonback z ∧ ¬cellsDisjoint z.2.2 ∧ 0< circleRepeats z.2.2) v,
    glueBranchField ε f 2 v,contractedRepresentativeField ε f v]

/-- Samplewise equality with the actual signed first-location remainder. -/
theorem remaining_contacts_four_fields {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : remainingPaidContacts ε f v = ∑ j,firstContactFields ε f v j := by
  rw [remaining_contacts_canonical_expansion,Fin.sum_univ_four]
  let a := terminalAmplitude (d:=d) ε f
  let A := pairSector f a (fun z => terminalNonback z ∧ cellsDisjoint z.2.2 ∧ ¬paidContacts z) v
  let B := pairSector f a (fun z => terminalNonback z ∧ ¬cellsDisjoint z.2.2 ∧ 0< circleRepeats z.2.2) v
  change _ = A+B+glueBranchField ε f 2 v+contractedRepresentativeField ε f v
  apply congrArg (fun W : Mat d => W+glueBranchField ε f 2 v+contractedRepresentativeField ε f v)
  ext i j
  simp only [A,B,pairSector,Matrix.add_apply,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hc : cellsDisjoint z.2.2 <;> by_cases hk : circleRepeats z.2.2=0 <;>
    by_cases hn : terminalNonback z <;> by_cases hpin : z.source=i ∧ z.target=j <;>
    simp [a,hc,hk,hn,hpin,glueOverlap,paidContacts,Nat.pos_iff_ne_zero]

/-- Four same-sample first-location bounds and the later signed estimate
are sufficient at the stated per-field constants. -/
theorem lowLevelTail_of_four_contact_fields {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hfields : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ j : Fin 4, gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/4096 < ‖firstContactFields ε f v j‖} ≤
        ENNReal.ofReal (1/(256*(d:ℝ)^2)))
    (hlater : ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ s ∈ Finset.Icc 2 (2*(12*degree ε d+2)), gaussianSample d (m d)
        {v | (d:ℝ)^(-(1/2:ℝ)+ε/8)/256 < ‖frequencyNonfreshDifference ε f s v‖} ≤
          ENNReal.ofReal (1/(16*(d:ℝ)^2))) :
    LowLevelTail ε m b (witness hε hu).size := by
  apply lowLevelTail_of_contact_core_and_later hε hu hs fam _ hlater
  filter_upwards [hfields] with d h f
  let r := (d:ℝ)^(-(1/2:ℝ)+ε/8)
  let E := fun j : Fin 4 => {v : Fin (m d) → Fin d → ℝ | r/4096<‖firstContactFields ε f v j‖}
  have hsub : {v : Fin (m d) → Fin d → ℝ | r/1024 < ‖remainingPaidContacts ε f v‖} ⊆ ⋃ j,E j := by
    intro v hv
    by_contra he
    have hgood (j : Fin 4) : ‖firstContactFields ε f v j‖ ≤ r/4096 :=
      le_of_not_gt (fun hh => he (Set.mem_iUnion.mpr ⟨j,hh⟩))
    have ht := (norm_sum_le (s:=Finset.univ) (f:=firstContactFields ε f v)).trans
      (Finset.sum_le_sum (fun j _ => hgood j))
    rw [←remaining_contacts_four_fields,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    try simp only [Set.mem_ofPred_eq] at hv
    exact hv.not_ge (ht.trans_eq (by ring))
  apply (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun j _ => h j)).trans ?_))
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_first_polynomial_fields` -/

section

/-! # Three explicit survivor fields for the first semicircle collision

At the first frequency only a vanishing exceptional probability is needed.
This removes the whole quadratic glue field and all contracted pairs with
two or more shared rows. Of the one-row contracted pairs only those above
the total-cost cutoff and below the product-cost cutoff remain. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof HorizontalTasks
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

private def glueTerminal {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) := terminalNonback z ∧ glueOverlap z

private def twoOrMore {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) := glueTerminal z ∧ 2≤ rowRepeats z.2.2

private def highProduct {d m : ℕ} {f : DerivationTree →₀ ℝ} (η ξ : ℝ) (z : PairRecord f d m) : Prop :=
  (glueTerminal z ∧ rowRepeats z.2.2=1) ∧ ¬twoRowPowerFits ξ z ∧ (d:ℝ)^(1/2-η/2)≤(z.1.val.cost:ℝ)*z.2.1.val.cost

def oneRowPowerSurvivor {d m : ℕ} {f : DerivationTree →₀ ℝ} (η ξ : ℝ) (z : PairRecord f d m) : Prop :=
  (terminalNonback z ∧ glueOverlap z ∧ rowRepeats z.2.2=1) ∧ ¬twoRowPowerFits ξ z ∧
    (z.1.val.cost:ℝ)*z.2.1.val.cost<(d:ℝ)^(1/2-η/2)

/-- The disjoint-cell field, the extra-column overlap field, and the
single-shared-row contracted field with large sum and small product. -/
noncomputable def firstPolynomialSurvivor {d m : ℕ} (ε ξ : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) : Mat d :=
  firstContactFields ε f v 0 + firstContactFields ε f v 1 +
    glueSector f (terminalAmplitude (d:=d) ε f) (oneRowPowerSurvivor (ε/8) ξ) 0 v

theorem first_polynomial_contacts_split {d m : ℕ} (ε ξ : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    let a := terminalAmplitude (d:=d) ε f
    remainingPaidContacts ε f v = firstPolynomialSurvivor ε ξ f v +
      glueSector f a glueTerminal 2 v + glueSector f a twoOrMore 0 v +
      glueSector f a (oneRowPowerPart ξ (fun _ => True)) 0 v + glueSector f a (highProduct (ε/8) ξ) 0 v := by
  intro a
  let H := fun z : PairRecord f d m => rowRepeats z.2.2=1
  let L := fun z : PairRecord f d m => twoRowPowerFits ξ z
  let U := fun z : PairRecord f d m => (d:ℝ)^(1/2-(ε/8)/2)≤(z.1.val.cost:ℝ)*z.2.1.val.cost
  let Q := fun z : PairRecord f d m => glueTerminal z ∧ H z
  let N := fun z : PairRecord f d m => Q z ∧ ¬L z
  have hh : (fun z => glueTerminal z ∧ ¬H z)=twoOrMore := by
    funext z
    apply propext
    by_cases h : glueTerminal z
    · have hr := glueOverlap_has_row z h.2
      simp only [h,H,twoOrMore,true_and]
      omega
    · simp [h,twoOrMore]
  have hl : (fun z => Q z ∧ L z)=oneRowPowerPart ξ (fun _ => True) := by
    funext z
    simp [Q,H,L,glueTerminal,oneRowPowerPart,and_assoc]
  have hp : (fun z => N z ∧ U z)=highProduct (ε/8) ξ := by
    funext z
    simp [N,Q,H,L,U,highProduct,and_assoc]
  have hrest : (fun z => N z ∧ ¬U z)=oneRowPowerSurvivor (ε/8) ξ := by
    funext z
    simp [N,Q,H,L,U,oneRowPowerSurvivor,glueTerminal,and_assoc]
  have hc := glueSector_partition f a glueTerminal H 0 v
  rw [hh] at hc
  change glueSector f a glueTerminal 0 v = glueSector f a Q 0 v + glueSector f a twoOrMore 0 v at hc
  rw [glueSector_partition f a Q L,hl] at hc
  change glueSector f a glueTerminal 0 v = (glueSector f a (oneRowPowerPart ξ (fun _ => True)) 0 v +
    glueSector f a N 0 v) + glueSector f a twoOrMore 0 v at hc
  rw [glueSector_partition f a N U,hp,hrest] at hc
  have hq := glueSector_terminal ε f 2 v
  have h0 := glueSector_terminal ε f 0 v
  simp only [glueFactor,show (2:Fin 3)≠0 by decide,ite_false,one_smul] at hq
  simp only [glueFactor,ite_true,contracted_glue_field_sum] at h0
  rw [remaining_contacts_four_fields,Fin.sum_univ_four]
  change firstContactFields ε f v 0+firstContactFields ε f v 1+glueBranchField ε f 2 v+contractedRepresentativeField ε f v=_
  rw [←hq,←h0]
  change _+_+glueSector f a glueTerminal 2 v+glueSector f a glueTerminal 0 v=_
  rw [hc]
  dsimp only [firstPolynomialSurvivor,a]
  ac_rfl

theorem good_of_inverse_power {m : ℕ → ℕ} (p : ℝ) (hp : 0< p)
    (E : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Prop)
    (h : ∀ᶠ d : ℕ in atTop,gaussianSample d (m d) {v | ¬E d v}≤ ENNReal.ofReal (1/(d:ℝ)^p)) : GaussianSampleGood E := by
  have hz : Tendsto (fun d : ℕ => 1/(d:ℝ)^p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have he := ENNReal.tendsto_ofReal hz
  rw [ENNReal.ofReal_zero] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he (.of_forall fun _ => zero_le) h

theorem calibrated_first_polynomial_contacts_good {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖remainingPaidContacts ε f v - firstPolynomialSurvivor ε (ε/800) f v‖ ≤ (d:ℝ)^(-(1/2:ℝ)+ε/8)/32) := by
  let f := fun d => retainedWith ε b (witness hε hu).size d
  let r := fun d : ℕ => (d:ℝ)^(-(1/2:ℝ)+ε/8)
  let a := fun d => terminalAmplitude (d:=d) ε (f d)
  let Q := fun d => glueSector (d:=d) (m:=m d) (f d) (a d) glueTerminal 2
  let H := fun d => glueSector (d:=d) (m:=m d) (f d) (a d) twoOrMore 0
  let A := fun d => glueSector (d:=d) (m:=m d) (f d) (a d) (oneRowPowerPart (ε/800) (fun _ => True)) 0
  let B := fun d => glueSector (d:=d) (m:=m d) (f d) (a d) (highProduct (ε/8) (ε/800)) 0
  have hη : 0<ε/8 := by positivity
  have hL : (0:ℝ)<128 := by norm_num
  have hcut : min ((ε/8)/100) (1/100:ℝ)=ε/800 := by rw [min_eq_left (by linarith)]; ring
  have hq : GaussianSampleGood (fun d v => ‖Q d v‖≤ r d/128) := by
    apply good_of_inverse_power (ε/8) hη
    filter_upwards [calibrated_glue_weak_tail hη hL (by decide) (calibrated_quadratic_one_energy hε hu hs fam)] with d hd
    simpa only [Q,f,r,not_le,one_div,Real.rpow_neg (Nat.cast_nonneg _)] using
      hd (a d) glueTerminal (terminalAmplitude_sq ε _) (fun z hz => ⟨hz.2,glueOverlap_has_row z hz.2⟩)
  have hh : GaussianSampleGood (fun d v => ‖H d v‖≤ r d/128) := by
    apply good_of_inverse_power (ε/8) hη
    filter_upwards [calibrated_glue_weak_tail hη hL (by decide) (calibrated_contracted_two_energy hε hu hs fam)] with d hd
    simpa only [H,f,r,not_le,one_div,Real.rpow_neg (Nat.cast_nonneg _)] using
      hd (a d) twoOrMore (terminalAmplitude_sq ε _) (fun _ hz => ⟨hz.1.2,hz.2⟩)
  have ha : GaussianSampleGood (fun d v => ‖A d v‖≤ r d/128) := by
    apply good_of_inverse_power ((ε/8)/8) (by positivity)
    filter_upwards [calibrated_one_row_polynomial_tail hε hu hs fam hη hL (by norm_num : (0:ℝ)<1)] with d hd
    simpa only [not_le,hcut,one_mul] using hd (fun _ => True)
  have hb : GaussianSampleGood (fun d v => ‖B d v‖≤ r d/128) := by
    apply good_of_inverse_power ((ε/8)/2) (by positivity)
    filter_upwards [calibrated_high_product_glue_tail hε hu hs fam hη hL (by norm_num : (0:ℝ)<1)] with d hd
    simpa only [not_le,one_mul] using hd (a d) (highProduct (ε/8) (ε/800)) (terminalAmplitude_sq ε _)
      (fun _ hz => ⟨hz.1.1.2,hz.2.2⟩)
  apply (((hq.and hh).and ha).and hb).mono
  filter_upwards with d v hh
  have he := first_polynomial_contacts_split ε (ε/800) (f d) v
  let S := firstPolynomialSurvivor ε (ε/800) (f d) v
  change remainingPaidContacts ε (f d) v=S+Q d v+H d v+A d v+B d v at he
  change ‖remainingPaidContacts ε (f d) v-S‖≤ r d/32
  rw [he]
  rw [show S+Q d v+H d v+A d v+B d v-S=Q d v+H d v+A d v+B d v by abel]
  have ht := (norm_add_le (Q d v+H d v+A d v) (B d v)).trans (add_le_add
    ((norm_add_le (Q d v+H d v) (A d v)).trans (add_le_add
      ((norm_add_le (Q d v) (H d v)).trans (add_le_add hh.1.1.1 hh.1.1.2)) hh.1.2)) hh.2)
  exact ht.trans_eq (by ring)

/-- The first semicircle collision is coupled to the three survivors on the
original Gaussian sample at the radius used by the endpoint assembly. -/
theorem calibrated_first_collision_polynomial_good {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖semicircleCollision f 1 v-firstPolynomialSurvivor ε (ε/800) f v‖≤(d:ℝ)^(-(1/2:ℝ)+ε/8)/16) := by
  apply ((calibrated_first_collision_core_good hε hu hs fam).and (calibrated_first_polynomial_contacts_good hε hu hs fam)).mono
  filter_upwards with d v hh
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hh.1 hh.2).trans_eq (by ring))

theorem first_collision_good_of_polynomial_survivor {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b)
    (hS : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖firstPolynomialSurvivor ε (ε/800) f v‖≤(d:ℝ)^(-(1/2:ℝ)+ε/8)/16)) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖semicircleCollision f 1 v‖≤(d:ℝ)^(-(1/2:ℝ)+ε/8)/8) := by
  apply ((calibrated_first_collision_polynomial_good hε hu hs fam).and hS).mono
  filter_upwards with d v hh
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hh.1 hh.2).trans_eq (by ring))

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_full_operator` -/

section

/-! # The full one-shared-row contracted matrix at the first-location radius

The dyadic operator energies apply all the way to the retained-tree
cutoff. Both the complete one-row field and its previous high-total,
low-product remainder therefore disappear at the first frequency. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open private row_perm_nonback row_perm_overlap row_perm_repeats from roadmap.critical_glue_row_structure_average
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep
open EllipsoidFitting.Roadmap.FirstFluctuation (good_of_inverse_power)

theorem calibrated_one_row_full_energy {ε θ : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hθ : 0<θ) :
    OneRowFullEnergy hε hu m b θ :=
  one_row_full_energy_of_bands hε hu hθ (calibrated_one_row_band_energy hε hu hs fam (by positivity))

private theorem one_row_good {ε η L : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hη : 0<η) (hL : 0< L)
    (P : (d : ℕ) → PairRecord (retainedWith ε b (witness hε hu).size d) d (m d) → Prop)
    (hc : ∀d,columnInvariant (P d)) (hr : ∀d,rowInvariant (P d)) (hp : ∀ d z,P d z → glueOverlap z ∧ rowRepeats z.2.2=1) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖glueSector f (terminalAmplitude (d:=d) ε f) (P d) 0 v‖ ≤ (d:ℝ)^(-(1/2:ℝ)+η)/L) := by
  apply good_of_inverse_power (η/2) (by positivity)
  filter_upwards [one_row_full_tail_of_energy hη hL (calibrated_one_row_full_energy hε hu hs fam hη)] with d hd
  simpa only [not_le] using hd _ (P d) (terminalAmplitude_sq ε _) (hc d) (hr d) (hp d)

/-- The entire one-row contracted branch, with its original signed
amplitude, meets every fixed share of the first-location radius. -/
theorem calibrated_full_one_row_good {ε η L : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hη : 0<η) (hL : 0< L) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖glueSector f (terminalAmplitude (d:=d) ε f) (fun z => terminalNonback z ∧ glueOverlap z ∧ rowRepeats z.2.2=1) 0 v‖ ≤
        (d:ℝ)^(-(1/2:ℝ)+η)/L) := by
  apply one_row_good hε hu hs fam hη hL
  · exact fun _ => terminal_glue_mask_invariant (·=1)
  · intro d e z
    simp only [row_perm_nonback,row_perm_overlap,row_perm_repeats]
  · exact fun _ _ hz => hz.2

theorem calibrated_one_row_survivor_good {ε η L : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hη : 0<η) (hL : 0< L)
    (ξ : ℝ) : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖glueSector f (terminalAmplitude (d:=d) ε f) (oneRowPowerSurvivor (ε/8) ξ) 0 v‖ ≤ (d:ℝ)^(-(1/2:ℝ)+η)/L) := by
  apply one_row_good hε hu hs fam hη hL
  · intro d e z
    exact and_congr (terminal_glue_mask_invariant (·=1) e z) Iff.rfl
  · intro d e z
    simp only [oneRowPowerSurvivor,row_perm_nonback,row_perm_overlap,row_perm_repeats]
    rfl
  · exact fun _ _ hz => hz.1.2

end EllipsoidFitting.Roadmap.FirstFluctuation

end
