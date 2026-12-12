import roadmap.critical_glue_full_operator
import roadmap.critical_glue_fiber_root_count
import roadmap.critical_glue_fiber_unit_tail
import roadmap.critical_nonback_cost_contact
import graph.polynomial.vertical.rsc

/-!
# Critical occupied leading energy

This module collects the following parts, each in its own section:

- `critical_nonback_disjoint_good`: One extra shared column in the disjoint-cell remainder
- `critical_glue_full_coupling`: The two remaining paid contacts at the first frequency
- `critical_occupied_leading_fiber`: The leading Hermite fiber for arbitrary occupied-cell intersections
- `critical_occupied_hidden_columns`: Hidden column labels after Wick contractions
- `critical_occupied_leading_energy`: Operator energy of the leading occupied Hermite field
-/

/-! ## `critical_nonback_disjoint_good` -/

section

/-! # One extra shared column in the disjoint-cell remainder

A shared row supplies an inverse dimension of Frobenius energy at the
first location. With separated rows the second cost moment of each tree
pays for two column identifications. The seven signed contact classes
therefore reduce to the class with separated rows and one extra column.
-/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof HorizontalTasks
open private cell_cost_energy_of_price from roadmap.critical_nonback_cost_contact
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

/-- Full-cost energy at a fixed row and circle contact count. -/
theorem calibrated_disjoint_secondary_bin_energy {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      ∀ (h k : ℕ) (a : f.support → f.support → ℝ) (P : PairRecord f d (m d) → Prop),
      h≤1 → k≤4 → (h=1 ∨ 2≤ k) → (∀ t u,(a t u)^2≤(f t.val*f u.val)^2) →
      (∀z,P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k) →
      (∫v,frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d (m d))≤ C/d := by
  refine ⟨(32*2^40)*(5000*(300000000:ℝ)^2),by positivity,?_⟩
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,witness_contact_sample_lower hε hu fam,
    witness_pair_columns hε hu] with d ⟨hd,hm,hb,_,_,hM⟩ hm2 hcol f h k a P hh hk hpaid ha hP
  let S := (witness hε hu).size d
  let γ := aspect d (m d)
  let M := FiniteForcing.costMoment γ f
  have hg : 0≤γ := by dsimp [γ,aspect]; positivity
  have hM0 : 0≤ M := Finset.sum_nonneg (fun _ _ => by positivity)
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hm0 : (0:ℝ) < m d := by exact_mod_cast hd.trans_le hm
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hS : (4*(S:ℝ)+1)^2≤ d := hcol.trans ((Real.rpow_le_rpow_of_exponent_le hd1
    (by norm_num : (1/2:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have hprice (t u : f.support) :
      (625*(t.val.cost:ℝ)*u.val.cost/(m d:ℝ))^h*(9*(t.val.cost:ℝ)*u.val.cost/(d:ℝ))^k ≤
      (5000/(d:ℝ)^2)*(t.val.cost:ℝ)^2*(u.val.cost:ℝ)^2 := by
    let W := (t.val.cost:ℝ)*u.val.cost
    have ht : (t.val.cost:ℝ)≤ S := by exact_mod_cast retained_support_cost _ _ _ _ _ t.property
    have hu : (u.val.cost:ℝ)≤ S := by exact_mod_cast retained_support_cost _ _ _ _ _ u.property
    have hW : 1≤ W := by
      simpa only [one_mul] using mul_le_mul (show (1:ℝ)≤ t.val.cost by exact_mod_cast t.val.cost_pos)
        (show (1:ℝ)≤ u.val.cost by exact_mod_cast u.val.cost_pos) (by norm_num) (Nat.cast_nonneg _)
    have hW2 : W≤ W^2 := by nlinarith only [mul_le_mul_of_nonneg_left hW (zero_le_one.trans hW)]
    have h9 : 9*W/d≤1 := by
      apply (div_le_one hd0).mpr
      have htt := mul_le_mul ht hu (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      dsimp only [W]
      nlinarith only [htt,hS,(Nat.cast_nonneg S : (0:ℝ)≤ S)]
    have h90 : 0≤9*W/d := by dsimp [W]; positivity
    rw [show 9*(t.val.cost:ℝ)*u.val.cost=9*W by dsimp [W]; ring,
      show 625*(t.val.cost:ℝ)*u.val.cost=625*W by dsimp [W]; ring,
      show 5000/(d:ℝ)^2*(t.val.cost:ℝ)^2*(u.val.cost:ℝ)^2=5000*W^2/(d:ℝ)^2 by dsimp [W]; ring]
    by_cases h1 : h=1
    · rw [h1,pow_one]
      have hh' : 625*W/(m d:ℝ)≤5000*W^2/(d:ℝ)^2 := by
        rw [div_le_div_iff₀ hm0 (sq_pos_of_pos hd0)]
        have hm' : (d:ℝ)^2≤8*(m d:ℝ) := by linarith only [hm2]
        exact (mul_le_mul_of_nonneg_left hm' (by positivity : 0≤625*W)).trans
          ((show 625*W*(8*(m d:ℝ))=(5000*(m d:ℝ))*W by ring).le.trans
            ((mul_le_mul_of_nonneg_left hW2 (by positivity)).trans_eq (by ring)))
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h90 h9)).trans hh'
    · rw [show h=0 by omega,pow_zero,one_mul]
      apply (pow_le_pow_of_le_one h90 h9 (hpaid.resolve_left h1)).trans
      rw [div_pow,mul_pow]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (9:ℝ)^2≤5000) (sq_nonneg _)) (sq_nonneg _)
  have hz := cell_cost_energy_of_price hd (hd.trans_le hm) (by dsimp [γ,aspect]; positivity : 0≤γ)
    (by dsimp [γ,aspect]; ring) f (retained_support_proper _ _ _ _ hb) a ha P hP hprice
  have hM' : M^2≤(300000000:ℝ)^2 := pow_le_pow_left₀ hM0 hM 2
  have hpow : (2:ℝ)^(8*h+4*(k+3))≤2^40 := pow_le_pow_right₀ (by norm_num) (by omega)
  apply hz.trans
  change 32*2^(8*h+4*(k+3))*((d:ℝ)*(5000/(d:ℝ)^2)*M^2)≤_
  rw [show (d:ℝ)*(5000/(d:ℝ)^2)=5000/(d:ℝ) by field_simp]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num))
    (mul_le_mul_of_nonneg_left hM' (by positivity)) (by positivity) (by positivity)).trans_eq
  ring

private def secondaryBins : Finset (ℕ×ℕ) :=
  (Finset.range 2 ×ˢ Finset.range 5).filter fun w => w.1=1 ∨ 2≤ w.2

private theorem secondaryBins_mem {h k : ℕ} : (h,k)∈secondaryBins ↔ h≤1 ∧ k≤4 ∧ (h=1 ∨ 2≤ k) := by
  simp only [secondaryBins,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  omega

private theorem secondary_sum {d m : ℕ} (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hP : ∀z,P z → (rowRepeats z.2.2,circleRepeats z.2.2)∈secondaryBins)
    (v : Fin m → Fin d → ℝ) :
    pairSector f a P v = ∑w∈secondaryBins,pairSector f a (fun z => P z ∧ rowRepeats z.2.2=w.1 ∧ circleRepeats z.2.2=w.2) v := by
  ext i j
  simp only [pairSector,Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : P z ∧ z.source=i ∧ z.target=j
  · let key := (rowRepeats z.2.2,circleRepeats z.2.2)
    rw [ite_eq_left hz,Finset.sum_eq_single_of_mem key (hP z hz.1)]
    · simp only [key,hz.1,hz.2.1,hz.2.2,and_self,ite_true]
    · intro w _ h
      exact ite_eq_right (fun hw => h (Prod.ext hw.1.2.1.symm hw.1.2.2.symm))
  · rw [ite_eq_right hz]
    symm
    apply Finset.sum_eq_zero
    intro w _
    exact ite_eq_right (fun h => hz ⟨h.1.1,h.2⟩)

noncomputable def firstSingleColumn {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) : Mat d :=
  pairSector f (terminalAmplitude (d:=d) ε f) (fun z => terminalNonback z ∧ cellsDisjoint z.2.2 ∧
    rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=1) v

private def secondary {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) : Prop :=
  (terminalNonback z ∧ cellsDisjoint z.2.2 ∧ ¬paidContacts z) ∧ ¬(rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=1)

theorem first_disjoint_sub_single {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    firstContactFields ε f v 0 - firstSingleColumn ε f v =
      pairSector f (terminalAmplitude (d:=d) ε f) secondary v := by
  let P := fun z : PairRecord f d m => terminalNonback z ∧ cellsDisjoint z.2.2 ∧ ¬paidContacts z
  let Q := fun z : PairRecord f d m => rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=1
  have he : (fun z => P z ∧ Q z)=(fun z => terminalNonback z ∧ cellsDisjoint z.2.2 ∧ Q z) := by
    funext z
    apply propext
    constructor
    · exact fun h => ⟨h.1.1,h.1.2.1,h.2⟩
    · rintro ⟨hn,hc,hr,hk⟩
      exact ⟨⟨hn,hc,fun hb => by have H := hb.2; rw [hr,hk] at H; omega⟩,hr,hk⟩
  have H := pairSector_partition f (terminalAmplitude (d:=d) ε f) P Q v
  rw [he] at H
  change pairSector f _ P v-firstSingleColumn ε f v=_
  rw [H]
  change firstSingleColumn ε f v+_-firstSingleColumn ε f v=_
  abel

theorem calibrated_first_disjoint_single_good {ε η L : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hη : 0<η) (hL : 0< L) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖firstContactFields ε f v 0 - firstSingleColumn ε f v‖≤(d:ℝ)^(-(1/2:ℝ)+η)/L) := by
  obtain ⟨C,hC,hE⟩ := calibrated_disjoint_secondary_bin_energy hε hu hs fam
  let n := secondaryBins.card
  have hn : (0:ℝ)< n := by exact_mod_cast (Finset.card_pos.mpr ⟨(0,2),secondaryBins_mem.mpr (by decide)⟩ : 0< secondaryBins.card)
  let B := L*n
  have hB : 0< B := mul_pos hL hn
  have ht := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht0 : Tendsto (fun d : ℕ => (n:ℝ)*(1/(d:ℝ)^η)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=(n:ℝ))).mul (tendsto_const_nhds.div_atTop ht : Tendsto (fun d : ℕ => 1/(d:ℝ)^η) atTop (𝓝 0))
  have ht' := ENNReal.tendsto_ofReal ht0
  rw [ENNReal.ofReal_zero] at ht'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht' (.of_forall fun _ => zero_le) ?_
  filter_upwards [hE,ht.eventually_ge_atTop (C*B^2),eventually_ge_atTop (1:ℕ)] with d he hc hd
  let f := retainedWith ε b (witness hε hu).size d
  let a := terminalAmplitude (d:=d) ε f
  let r := (d:ℝ)^(-(1/2:ℝ)+η)
  let Q := fun (w : ℕ×ℕ) (z : PairRecord f d (m d)) => secondary z ∧ rowRepeats z.2.2=w.1 ∧ circleRepeats z.2.2=w.2
  let A := fun w => pairSector f a (Q w)
  let E := fun w => {v | r/B<‖A w v‖}
  have hd0 : (0:ℝ)< d := by exact_mod_cast hd
  have hr : 0< r := Real.rpow_pos_of_pos hd0 _
  have hp : C/d/(r/B)^2≤1/(d:ℝ)^η := by
    rw [show C/d/(r/B)^2 = C*B^2/(d*r^2) by field_simp,one_div,←Real.rpow_neg hd0.le]
    apply (div_le_iff₀ (by positivity)).mpr
    apply (show C*B^2≤(d:ℝ)^η from hc).trans_eq
    dsimp only [r]
    rw [←Real.rpow_mul_natCast hd0.le]
    calc (d:ℝ)^η = ((d:ℝ)^(-η)*(d:ℝ)^(1:ℝ))*(d:ℝ)^((-(1/2:ℝ)+η)*(2:ℕ)) := by
            rw [←Real.rpow_add hd0,←Real.rpow_add hd0]; congr 1; push_cast; ring
         _ = _ := by rw [Real.rpow_one]; ring
  have hmu (w) (hw : w∈secondaryBins) : gaussianSample d (m d) (E w)≤ ENNReal.ofReal (1/(d:ℝ)^η) := by
    obtain ⟨hh,hk,hp'⟩ := secondaryBins_mem.mp hw
    have he' := he w.1 w.2 a (Q w) hh hk hp' (terminalAmplitude_sq ε f)
      (fun z hz => ⟨hz.1.1.2.1,hz.2⟩)
    exact (pairSector_tail_of_energy f a _ (div_pos hr hB) he').trans (ENNReal.ofReal_le_ofReal hp)
  apply (measure_mono (t:=⋃w∈secondaryBins,E w) ?_).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hmu).trans ?_))
  · intro v hv
    by_contra h
    have hbound (w) (hw : w∈secondaryBins) : ‖A w v‖≤ r/B :=
      le_of_not_gt (fun hh => h (Set.mem_iUnion.mpr ⟨w,Set.mem_iUnion.mpr ⟨hw,hh⟩⟩))
    have hsum := (norm_sum_le secondaryBins (fun w => A w v)).trans (Finset.sum_le_sum hbound)
    rw [Finset.sum_const,nsmul_eq_mul] at hsum
    apply hv
    change ‖firstContactFields ε f v 0-firstSingleColumn ε f v‖≤ r/L
    rw [first_disjoint_sub_single,secondary_sum]
    · exact hsum.trans_eq (show (n:ℝ)*(r/B)=r/L by dsimp only [B]; field_simp)
    · intro z hz
      obtain h := contact_core_disjoint_counts z hz.1.1 hz.1.2.1 hz.1.2.2
      rw [secondaryBins_mem]
      simp only [Finset.mem_Icc] at h
      have hn' := hz.2
      omega
  · rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,nsmul_eq_mul]

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_glue_full_coupling` -/

section

/-! # The two remaining paid contacts at the first frequency

The signed difference from the single-column disjoint contact and the
extra-column overlap is the sum of four controlled terms. The three glue
terms run through the full tree-cost cutoff. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
open EllipsoidFitting.Roadmap.FirstFluctuation (good_of_inverse_power)
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

private def terminalGlue {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) := terminalNonback z ∧ glueOverlap z
private def singleGlue {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) := terminalNonback z ∧ glueOverlap z ∧ rowRepeats z.2.2=1
private def multipleGlue {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) := terminalGlue z ∧ 2≤ rowRepeats z.2.2

theorem paid_sub_full_contacts {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    let a := terminalAmplitude (d:=d) ε f
    remainingPaidContacts ε f v - (firstSingleColumn ε f v + firstContactFields ε f v 1) =
      (firstContactFields ε f v 0 - firstSingleColumn ε f v) + glueSector f a terminalGlue 2 v +
        glueSector f a singleGlue 0 v + glueSector f a multipleGlue 0 v := by
  intro a
  have hq := glueSector_terminal ε f 2 v
  have h0 := glueSector_terminal ε f 0 v
  simp only [glueFactor,show (2:Fin 3)≠0 by decide,ite_false,one_smul] at hq
  simp only [glueFactor,ite_true,contracted_glue_field_sum] at h0
  have he := glueSector_partition f a terminalGlue (fun z => rowRepeats z.2.2=1) 0 v
  have h₁ : (fun z : PairRecord f d m => terminalGlue z ∧ rowRepeats z.2.2=1)=singleGlue := by
    funext z; simp only [terminalGlue,singleGlue,and_assoc]
  have h₂ : (fun z : PairRecord f d m => terminalGlue z ∧ ¬rowRepeats z.2.2=1)=multipleGlue := by
    funext z
    apply propext
    by_cases h : terminalGlue z
    · have hr := glueOverlap_has_row z h.2
      simp only [h,multipleGlue,true_and]
      omega
    · simp [h,multipleGlue]
  rw [h₁,h₂] at he
  rw [remaining_contacts_four_fields,Fin.sum_univ_four]
  change (_+_+glueBranchField ε f 2 v+contractedRepresentativeField ε f v)-_=_
  rw [←hq,←h0]
  change (_+_+glueSector f a terminalGlue 2 v+glueSector f a terminalGlue 0 v)-_=_
  rw [he]
  abel

/-- The first location can allocate any fixed positive share of its
critical operator radius to the full-cost coupling error. -/
theorem calibrated_paid_full_contact_good {ε η L : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hη : 0<η) (hL : 0< L) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖remainingPaidContacts ε f v - (firstSingleColumn ε f v + firstContactFields ε f v 1)‖≤(d:ℝ)^(-(1/2:ℝ)+η)/L) := by
  let f := fun d => retainedWith ε b (witness hε hu).size d
  let r := fun d : ℕ => (d:ℝ)^(-(1/2:ℝ)+η)
  let a := fun d => terminalAmplitude (d:=d) ε (f d)
  let Q := fun d => glueSector (d:=d) (m:=m d) (f d) (a d) terminalGlue 2
  let H := fun d => glueSector (d:=d) (m:=m d) (f d) (a d) multipleGlue 0
  let O := fun d => glueSector (d:=d) (m:=m d) (f d) (a d) singleGlue 0
  let D := fun d (v : Fin (m d) → Fin d → ℝ) => firstContactFields ε (f d) v 0 - firstSingleColumn ε (f d) v
  have hL' : 0<4*L := by positivity
  have hq : GaussianSampleGood (fun d v => ‖Q d v‖≤ r d/(4*L)) := by
    apply good_of_inverse_power η hη
    filter_upwards [calibrated_glue_weak_tail hη hL' (by decide) (calibrated_quadratic_one_energy hε hu hs fam)] with d hd
    simpa only [Q,f,r,not_le,one_div,Real.rpow_neg (Nat.cast_nonneg _)] using
      hd (a d) terminalGlue (terminalAmplitude_sq ε _) (fun z hz => ⟨hz.2,glueOverlap_has_row z hz.2⟩)
  have hh : GaussianSampleGood (fun d v => ‖H d v‖≤ r d/(4*L)) := by
    apply good_of_inverse_power η hη
    filter_upwards [calibrated_glue_weak_tail hη hL' (by decide) (calibrated_contracted_two_energy hε hu hs fam)] with d hd
    simpa only [H,f,r,not_le,one_div,Real.rpow_neg (Nat.cast_nonneg _)] using
      hd (a d) multipleGlue (terminalAmplitude_sq ε _) (fun _ hz => ⟨hz.1.2,hz.2⟩)
  have ho : GaussianSampleGood (fun d v => ‖O d v‖≤ r d/(4*L)) := calibrated_full_one_row_good hε hu hs fam hη hL'
  have hd : GaussianSampleGood (fun d v => ‖D d v‖≤ r d/(4*L)) := calibrated_first_disjoint_single_good hε hu hs fam hη hL'
  apply (((hd.and hq).and ho).and hh).mono
  filter_upwards with d v hv
  change ‖remainingPaidContacts ε (f d) v - (firstSingleColumn ε (f d) v + firstContactFields ε (f d) v 1)‖≤ r d/L
  rw [paid_sub_full_contacts]
  have ht := (norm_add_le (D d v + Q d v + O d v) (H d v)).trans (add_le_add
    ((norm_add_le (D d v+Q d v) (O d v)).trans (add_le_add ((norm_add_le (D d v) (Q d v)).trans (add_le_add hv.1.1.1 hv.1.1.2)) hv.1.2)) hv.2)
  exact ht.trans_eq (by ring)

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_occupied_leading_fiber` -/

section

/-! # The leading Hermite fiber for arbitrary occupied-cell intersections

When no scalar factor contracts, the two local degrees add. A degree-eight
row identifies a shared sample. Recording just the right-hand degree on its
occupied cells recovers the separated pair. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (owner leftF rightF)
open private T from roadmap.critical_nonback_geometry
open private placed_row_degree from roadmap.critical_nonback_cell_lift
open private rowRepeats_eq from roadmap.critical_nonback_geometry_asymmetric_count
open EllipsoidFitting.Roadmap.FirstFluctuation (low high split_low split_high)
variable {f : DerivationTree →₀ ℝ} {d m : ℕ}

/-- The Hermite mode with no contractions in the product of the two trees. -/
noncomputable def occupiedLeadingIndex (z : PairRecord f d m) (s : Fin m) (c : Fin d) : Fin 5 :=
  ⟨(leftF z s c).val+(rightF z s c).val,by have := (leftF z s c).isLt; have := (rightF z s c).isLt; omega⟩

private noncomputable def sharedRows (F : Fin m → Fin d → Fin 5) :=
  Finset.univ.filter (fun s => (∑c,(F s c).val)=8)

private noncomputable def sharedCells (F : Fin m → Fin d → Fin 5) :=
  Finset.univ.filter (fun p : Fin m × Fin d => p.1∈sharedRows F ∧ F p.1 p.2≠0)

private theorem leading_shared_rows (z : PairRecord f d m) (s : Fin m) :
    s∈sharedRows (occupiedLeadingIndex z) ↔ s∈Set.range z.2.2.leftSquare ∧ s∈Set.range z.2.2.rightSquare := by
  simp only [sharedRows,Finset.mem_filter,Finset.mem_univ,true_and,occupiedLeadingIndex,Finset.sum_add_distrib]
  rw [show (∑c,(leftF z s c).val)=_ from placed_row_degree ..,
    show (∑c,(rightF z s c).val)=_ from placed_row_degree ..]
  split_ifs <;> simp_all

private theorem shared_cell_count (z : PairRecord f d m) :
    (sharedCells (occupiedLeadingIndex z)).card ≤ 8*rowRepeats z.2.2 := by
  let F := occupiedLeadingIndex z
  let U := Finset.univ.filter (fun a => z.2.2.rightSquare a∈Set.range z.2.2.leftSquare)
  have hu : sharedRows F=U.image z.2.2.rightSquare := by
    ext s
    rw [leading_shared_rows,Finset.mem_image]
    constructor
    · rintro ⟨hl,b,rfl⟩
      exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ b,hl⟩,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨(Finset.mem_filter.mp hb).2,Set.mem_range_self b⟩
  have hrow (s : Fin m) : (∑c : Fin d,if s∈sharedRows F ∧ F s c≠0 then 1 else 0) ≤
      if s∈sharedRows F then 8 else 0 := by
    by_cases h : s∈sharedRows F
    · simp only [h,true_and,ite_true]
      apply le_trans _ (Finset.mem_filter.mp h).2.le
      apply Finset.sum_le_sum
      intro c _
      split_ifs with hn
      · exact Nat.pos_of_ne_zero (fun hz => hn (Fin.ext hz))
      · exact Nat.zero_le _
    · simp [h]
  rw [sharedCells,Finset.card_filter,Fintype.sum_prod_type]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun s _ => hrow s)).trans_eq
  rw [Finset.sum_ite_mem_eq,Finset.sum_const,nsmul_eq_mul,hu,Finset.card_image_of_injective _ z.2.2.rightSquare.injective,rowRepeats_eq]
  simp only [Nat.cast_id,mul_comm,U]

private theorem split_sum (z : PairRecord f d m) (s : Fin m) (c : Fin d) :
    ((splitRecord z).rowIndex (low s) c).val+((splitRecord z).rowIndex (high s) c).val =
      (occupiedLeadingIndex z s c).val := by
  rw [split_low,split_high]
  by_cases hs : s∈owner z
  · simp [hs,occupiedLeadingIndex]
  · have hn : s∉Set.range z.2.2.leftSquare := by simpa only [owner,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using hs
    have hz : leftF z s c=0 := (T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hn _
    simp [hs,occupiedLeadingIndex,hz]

private theorem split_high_outside (z : PairRecord f d m) (s : Fin m) (c : Fin d)
    (h : (s,c)∉sharedCells (occupiedLeadingIndex z)) : (splitRecord z).rowIndex (high s) c=0 := by
  by_contra hn
  have hsplit := split_sum z s c
  have hpos : (occupiedLeadingIndex z s c).val≠0 := by
    have : ((splitRecord z).rowIndex (high s) c).val≠0 := fun hz => hn (Fin.ext hz)
    omega
  rw [split_high] at hn
  by_cases ho : s∈owner z
  · rw [ite_eq_left ho] at hn
    have hl : s∈Set.range z.2.2.leftSquare := by simpa only [owner,Finset.mem_image,Finset.mem_univ,true_and,Set.mem_range] using ho
    have hr : s∈Set.range z.2.2.rightSquare := by
      by_contra hno
      exact hn ((T _).placedIndex_eq_zero_of_not_mem_squareRange _ _ _ hno _)
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(leading_shared_rows z s).mpr ⟨hl,hr⟩,fun he => hpos (congrArg Fin.val he)⟩)
  · simp [ho] at hn

/-- The orbit-weighted fiber of a fully uncontracted mode, including arbitrary
intersections of occupied cells, pays no power of dimension. -/
theorem occupied_leading_orbit_fiber (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    (P : PairRecord f d m → Prop) (h k : ℕ) (hp : ∀z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k)
    (i j : Fin d) (F : Fin m → Fin d → Fin 5) :
    (∑z∈Finset.univ.filter (fun z => (P z ∧ z.source=i ∧ z.target=j) ∧ occupiedLeadingIndex z=F),
      orbitPrice z.1.val*orbitPrice z.2.1.val) ≤ (3:ℝ)^(8*h)*32*2^(4*(k+3)) := by
  let E := Finset.univ.filter (fun z => (P z ∧ z.source=i ∧ z.target=j) ∧ occupiedLeadingIndex z=F)
  let H := sharedCells F
  let tag := fun (z : PairRecord f d m) (p : H) => (splitRecord z).rowIndex (high p.val.1) p.val.2
  let wt := fun z : PairRecord f d m => orbitPrice z.1.val*orbitPrice z.2.1.val
  let wt' := fun z : PairRecord f d (m+m) => orbitPrice z.1.val*orbitPrice z.2.1.val
  have hE {z} (hz : z∈E) : (P z ∧ z.source=i ∧ z.target=j) ∧ occupiedLeadingIndex z=F := (Finset.mem_filter.mp hz).2
  change (∑z∈E,wt z)≤_
  by_cases hne : E.Nonempty
  · obtain ⟨w,hw⟩ := hne
    have hcard : H.card≤8*h := by
      simpa only [(hE hw).2,(hp w (hE hw).1.1).1] using shared_cell_count w
    have htag (g : H → Fin 3) : ∑z∈E.filter (fun z => tag z=g),wt z≤(32:ℝ)*2^(4*(k+3)) := by
      let D := E.filter (fun z => tag z=g)
      by_cases hn : D.Nonempty
      · obtain ⟨y,hy⟩ := hn
        obtain ⟨hyE,hyg⟩ := Finset.mem_filter.mp hy
        let F' := (splitRecord y).rowIndex
        let Q := fun z : PairRecord f d (m+m) => z.Separate ∧ circleRepeats z.2.2=k
        let Y := Finset.univ.filter (fun z => (Q z ∧ z.source=i ∧ z.target=j) ∧ z.rowIndex=F')
        have hin : D.image splitRecord⊆Y := by
          rintro x hx
          obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨hzE,hzg⟩ := Finset.mem_filter.mp hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨⟨splitRecord_separate z,(hp z (hE hzE).1.1).2⟩,(hE hzE).1.2⟩,?_⟩
          have he (s : Fin m) (c : Fin d) : (splitRecord z).rowIndex (high s) c=(splitRecord y).rowIndex (high s) c := by
            by_cases hm : (s,c)∈H
            · exact congrFun (hzg.trans hyg.symm) ⟨(s,c),hm⟩
            · exact (split_high_outside z s c (by simpa only [(hE hzE).2] using hm)).trans
                (split_high_outside y s c (by simpa only [(hE hyE).2] using hm)).symm
          funext r c
          obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective r
          rcases s with s|s
          · apply Fin.ext
            have hz' := split_sum z s c
            have hy' := split_sum y s c
            rw [he,(hE hzE).2] at hz'
            rw [(hE hyE).2] at hy'
            exact Nat.add_right_cancel (hz'.trans hy'.symm)
          · exact he s c
        calc _ = ∑z∈D.image splitRecord,wt' z := by
               rw [Finset.sum_image (fun _ _ _ _ he => splitRecord_injective he)]
               rfl
             _ ≤ ∑z∈Y,wt' z := Finset.sum_le_sum_of_subset_of_nonneg hin (fun z _ _ => mul_nonneg (orbitPrice_pos _).le (orbitPrice_pos _).le)
             _ ≤ _ := by
               apply le_trans _ (row_contacts_orbit_sum_le_32 f hf Q (fun _ hz => hz) i j F')
               apply le_of_eq
               apply Finset.sum_congr _ (fun _ _ => rfl)
               ext z
               simp only [Y,Finset.mem_filter,Finset.mem_univ,true_and]
      · change (∑z∈D,wt z)≤_
        rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
        positivity
    rw [←Finset.sum_fiberwise E tag]
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun g _ => htag g)).trans
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) hcard) (by positivity : 0≤(32:ℝ)*2^(4*(k+3)))).trans_eq (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
    positivity

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_occupied_hidden_columns` -/

section

/-! # Hidden column labels after Wick contractions

An invisible interior column uses two pairs, while erasing the glued
boundary uses one. These counts hold even when both trees use the same
row and column labels. -/

open scoped Classical BigOperators
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative
open EllipsoidFitting.Roadmap.FirstFluctuation (leftF rightF)
open private T from roadmap.critical_nonback_geometry
open private single_column from roadmap.critical_nonback_geometry
open EllipsoidFitting.Roadmap.FirstFluctuation (labels_iff)
variable {f : DerivationTree →₀ ℝ} {d m : ℕ}

/-- The two trees each supply one factor for every pair at the given cell. -/
def ValidCellContractions (z : PairRecord f d m) (K : Fin m → Fin d → ℕ) : Prop :=
  ∀ s c, K s c ≤ (leftF z s c).val ∧ K s c ≤ (rightF z s c).val

/-- Total order of a Wick contraction. -/
def wickPairCount (K : Fin m → Fin d → ℕ) : ℕ := ∑ s, ∑ c, K s c

/-- Remaining Hermite mode after subtracting two degrees per contracted pair. -/
noncomputable def remainingOccupiedIndex (z : PairRecord f d m)
    (K : Fin m → Fin d → ℕ) (s : Fin m) (c : Fin d) : Fin 5 :=
  ⟨(occupiedLeadingIndex z s c).val - 2*K s c,
    (Nat.sub_le ..).trans_lt (occupiedLeadingIndex z s c).isLt⟩

/-- Originally used columns whose entire Hermite column vanishes, excluding
the two prescribed matrix-entry coordinates. -/
noncomputable def hiddenUnpinnedColumns (z : PairRecord f d m) (K : Fin m → Fin d → ℕ) :
    Finset (Fin d) :=
  z.2.2.coordinateLabels.filter fun c =>
    c≠z.source ∧ c≠z.target ∧ ∀ s, remainingOccupiedIndex z K s c=0

theorem occupied_leading_column_degree (z : PairRecord f d m) (c : Fin d) :
    (∑ s, (occupiedLeadingIndex z s c).val) =
      (if c∈Set.range z.2.2.leftCircle then if c=z.source ∨ c=z.glue then 1 else 2 else 0) +
      (if c∈Set.range z.2.2.rightCircle then if c=z.glue ∨ c=z.target then 1 else 2 else 0) := by
  simp only [occupiedLeadingIndex, Finset.sum_add_distrib]
  change colDegree (leftF z) c + colDegree (rightF z) c = _
  rw [single_column,single_column]
  simp only [PairRecord.glue,PairRecord.source,PairRecord.target,z.2.2.glue]

theorem occupied_cell_balance (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) (s : Fin m) (c : Fin d) :
    (remainingOccupiedIndex z K s c).val + 2*K s c = (occupiedLeadingIndex z s c).val := by
  apply Nat.sub_add_cancel
  obtain ⟨hl,hr⟩ := hK s c
  change 2*K s c≤(leftF z s c).val+(rightF z s c).val
  omega

private theorem erased_column_balance (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) {c : Fin d} (hz : ∀ s, remainingOccupiedIndex z K s c=0) :
    (∑ s,(occupiedLeadingIndex z s c).val) = 2 * ∑ s,K s c := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simpa only [hz,Fin.val_zero,zero_add] using (occupied_cell_balance z hK s c).symm

private theorem hidden_column_shared (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) {c : Fin d} (hc : c∈hiddenUnpinnedColumns z K) :
    c∈Set.range z.2.2.leftCircle ∧ c∈Set.range z.2.2.rightCircle := by
  obtain ⟨hused,_,_,hz⟩ := Finset.mem_filter.mp hc
  have hbal := erased_column_balance z hK hz
  rw [occupied_leading_column_degree] at hbal
  have hpos : 0 < ∑s,K s c := by
    obtain hl|hr := (labels_iff z c).mp hused <;> split_ifs at hbal <;> omega
  constructor
  · by_contra hn
    have hzero (s : Fin m) : K s c=0 := by
      have hz : leftF z s c=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hn
      simpa only [hz,Fin.val_zero,Nat.le_zero] using (hK s c).1
    simp [hzero] at hpos
  · by_contra hn
    have hzero (s : Fin m) : K s c=0 := by
      have hz : rightF z s c=0 := (T _).placedIndex_eq_zero_of_not_mem_circleRange _ _ _ _ hn
      simpa only [hz,Fin.val_zero,Nat.le_zero] using (hK s c).2
    simp [hzero] at hpos

/-- The number of pairs in any fully erased column away from the endpoints is
exactly two, except for the glued boundary, which consumes one. -/
theorem occupied_hidden_column_pair_count (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) {c : Fin d} (hc : c∈hiddenUnpinnedColumns z K) :
    (∑s,K s c) = if c=z.glue then 1 else 2 := by
  obtain ⟨hl,hr⟩ := hidden_column_shared z hK hc
  obtain ⟨_,hi,hj,hz⟩ := Finset.mem_filter.mp hc
  have h := erased_column_balance z hK hz
  rw [occupied_leading_column_degree,ite_eq_left hl,ite_eq_left hr] at h
  by_cases hg : c=z.glue <;> simp [hg,hi,hj] at h ⊢ <;> omega

/-- Each hidden column spends two pairs, with a single discount if the
glued coordinate itself disappears. -/
theorem occupied_hidden_unpinned_column_count (z : PairRecord f d m) {K : Fin m → Fin d → ℕ}
    (hK : ValidCellContractions z K) :
    2*(hiddenUnpinnedColumns z K).card ≤ wickPairCount K +
      if z.glue∈hiddenUnpinnedColumns z K then 1 else 0 := by
  let H := hiddenUnpinnedColumns z K
  have hpoint (c : Fin d) (hc : c∈H) : 2 ≤ (∑s,K s c)+(if c=z.glue then 1 else 0) := by
    rw [occupied_hidden_column_pair_count z hK hc]
    split_ifs <;> decide
  have hsum := Finset.sum_le_sum (s:=H) hpoint
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,Finset.sum_ite_eq'] at hsum
  have hsub : (∑c∈H,∑s,K s c)≤∑c,∑s,K s c :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
  have hall : (∑c,∑s,K s c)=wickPairCount K := Finset.sum_comm
  rw [hall] at hsub
  change 2*H.card ≤ wickPairCount K + (if z.glue∈H then 1 else 0)
  omega

theorem occupied_hidden_unpinned_column_count_le_pairs_add_one (z : PairRecord f d m)
    {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K) :
    2*(hiddenUnpinnedColumns z K).card ≤ wickPairCount K+1 := by
  have h := occupied_hidden_unpinned_column_count z hK
  split_ifs at h <;> omega

/-- Exactly two Wick pairs can erase at most one unpinned physical column. -/
theorem occupied_two_pairs_hide_at_most_one_column (z : PairRecord f d m)
    {K : Fin m → Fin d → ℕ} (hK : ValidCellContractions z K) (h₂ : wickPairCount K=2) :
    (hiddenUnpinnedColumns z K).card ≤ 1 := by
  have := occupied_hidden_unpinned_column_count_le_pairs_add_one z hK
  omega

end EllipsoidFitting.Roadmap.FirstFluctuation

end

/-! ## `critical_occupied_leading_energy` -/

section

/-! # Operator energy of the leading occupied Hermite field

At an occupied cell the highest Hermite term has the sum of the two
degrees. Its individual squared mass is bounded by the original
undecoupled two-tree second moment. -/

open Filter MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.FirstFluctuation
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof VerticalTailVariance DerivativeFourier
open EllipsoidFitting.Roadmap.FirstFluctuation (leftF rightF)
open private coordinate_square_product singleNorm from roadmap.critical_fluctuation_first

private def naturals {d m : ℕ} (F : Fin m → Fin d → Fin 5) (r : Fin m) (c : Fin d) : ℕ := (F r c).val

private theorem naturals_inj {d m : ℕ} {F G : Fin m → Fin d → Fin 5} : naturals F=naturals G ↔ F=G := by
  constructor
  · intro h; funext s c; exact Fin.ext (congrFun (congrFun h s) c)
  · exact congrArg _

private theorem weighted_inner {d m : ℕ} (F G : Fin m → Fin d → Fin 5) (a b : ℝ) :
    (∫v,(a*basis (naturals F) v)*(b*basis (naturals G) v) ∂gaussianSample d m) =
      if F=G then a*b*mass (naturals F) else 0 := by
  simp_rw [show ∀x y:ℝ,(a*x)*(b*y)=(a*b)*(x*y) by intro x y; ring]
  rw [integral_const_mul,basis_inner]
  by_cases h : F=G <;> simp [h,naturals_inj]

private theorem weighted_fourier_sum {I : Type*} [Fintype I] {d m : ℕ} {B : ℝ}
    (E : Finset I) (F : I → (Fin m → Fin d → Fin 5)) (a ρ : I → ℝ) (hρ : ∀ i,0<ρ i)
    (hcard : ∀ Z, (∑ w ∈ E.filter (fun w => F w = Z),ρ w) ≤ B) :
    (∫ v, (∑ w ∈ E,a w*basis (naturals (F w)) v)^2 ∂gaussianSample d m) ≤
      B*∑ w ∈ E,((a w)^2/ρ w)*mass (naturals (F w)) := by
  let c (Z : Fin m → Fin d → Fin 5) := ∑ w ∈ E.filter (fun w => F w=Z),a w
  have he (v) : (∑ w ∈ E,a w*basis (naturals (F w)) v) = ∑ Z,c Z*basis (naturals Z) v := by
    rw [←Finset.sum_fiberwise E F]
    apply Finset.sum_congr rfl
    intro Z _
    dsimp only [c]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
  have hnorm : (∫ v, (∑ Z,c Z*basis (naturals Z) v)^2 ∂gaussianSample d m) =
      ∑ Z,(c Z)^2*mass (naturals Z) := by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro Z _
      rw [integral_finsetSum]
      · simp [weighted_inner]
      · intro Y _
        exact (((basis_poly (naturals Y)).smul _).mul ((basis_poly (naturals Z)).smul _)).integrable
    · intro Z _
      apply integrable_finsetSum
      intro Y _
      exact (((basis_poly (naturals Y)).smul _).mul ((basis_poly (naturals Z)).smul _)).integrable
  simp_rw [he]
  rw [hnorm,←Finset.sum_fiberwise E F,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro Z _
  have hz := mass_nonneg (naturals Z)
  let T := E.filter (fun w => F w=Z)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun w => Real.sqrt (ρ w)) (fun w => a w/Real.sqrt (ρ w))
  have hl (w) : Real.sqrt (ρ w)*(a w/Real.sqrt (ρ w))=a w := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (hρ w))]
  simp_rw [hl,div_pow,Real.sq_sqrt (hρ _).le] at hcs
  have hb : (c Z)^2 ≤ B*(∑ w ∈ T,(a w)^2/ρ w) :=
    hcs.trans (mul_le_mul_of_nonneg_right (hcard Z) (Finset.sum_nonneg fun w _ => div_nonneg (sq_nonneg _) (hρ w).le))
  apply (mul_le_mul_of_nonneg_right hb hz).trans_eq
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]


noncomputable def occupiedLeadingSector {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) (v : Fin m → Fin d → ℝ) : Mat d :=
  fun i j => ∑z : PairRecord f d m, if P z ∧ z.source=i ∧ z.target=j then
    a z.1 z.2.1*basis (naturals (occupiedLeadingIndex z)) v else 0

theorem leading_poly {d m : ℕ} (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (i j : Fin d) : IsPolyFn (fun v => occupiedLeadingSector f a P v i j) := by
  unfold occupiedLeadingSector
  apply IsPolyFn.sum
  intro z _
  split_ifs
  · exact (basis_poly _).smul _
  · exact IsPolyFn.const _

private theorem local_mass_le (d : ℕ) (a b : Fin 3) :
    weight d (a.val+b.val)≤ singleNorm d a*singleNorm d b*squareRatio a b := by
  have h : ((a.val+b.val).factorial:ℝ)≤(a.val.factorial:ℝ)*b.val.factorial*squareRatio a b := by
    fin_cases a <;> fin_cases b <;> norm_num [squareRatio,Nat.factorial]
  calc _ = ((a.val+b.val).factorial:ℝ)*((d:ℝ)⁻¹^a.val*(d:ℝ)⁻¹^b.val) := by rw [weight,pow_add]
       _ ≤ _ := (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by dsimp [singleNorm]; rw [one_div]; ring)

private theorem mass_le_weight_sq {d m : ℕ} {f : DerivationTree →₀ ℝ} (z : PairRecord f d m) :
    mass (naturals (occupiedLeadingIndex z)) ≤ ∫ v,z.2.2.weight v^2 ∂gaussianSample d m := by
  have he v : z.2.2.weight v=coordinateHermite (leftF z) v*coordinateHermite (rightF z) v := by
    unfold PairLabeling.weight
    rw [(Cactus.encode _).toShape.labelingWeight_eq_coordinateHermite (Cactus.encode_index_le_two _),
        (Cactus.encode _).toShape.labelingWeight_eq_coordinateHermite (Cactus.encode_index_le_two _)]
  simp_rw [he,mul_pow]
  rw [coordinate_square_product]
  unfold mass
  calc
    _ ≤ ∏s,∏c,singleNorm d (leftF z s c)*singleNorm d (rightF z s c)*squareRatio (leftF z s c) (rightF z s c) := by
      apply Finset.prod_le_prod₀ ?_ ?_
      · exact fun _ _ => Finset.prod_nonneg (fun _ _ => by dsimp [weight]; positivity)
      · intro r _
        exact Finset.prod_le_prod₀ (fun _ _ => by dsimp [weight]; positivity) (fun c _ => local_mass_le d _ _)
    _ = _ := by simp only [kernelRatio,Nat.cast_prod,Finset.prod_mul_distrib]

private theorem leading_entry_energy {d m : ℕ} (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (P : PairRecord f d m → Prop) (B : ℝ)
    (ρ : f.support → f.support → ℝ) (hρ : ∀ t u,0<ρ t u)
    (hcard : ∀ i j F, (∑ z ∈ Finset.univ.filter (fun z : PairRecord f d m =>
      (P z ∧ z.source=i ∧ z.target=j) ∧ occupiedLeadingIndex z=F),ρ z.1 z.2.1) ≤ B) (i j : Fin d) :
    (∫ v, occupiedLeadingSector f a P v i j ^2 ∂gaussianSample d m) ≤
      B*∑ z : PairRecord f d m, if P z ∧ z.source=i ∧ z.target=j then
        ((a z.1 z.2.1)^2/ρ z.1 z.2.1)*(∫ v,z.2.2.weight v^2 ∂gaussianSample d m) else 0 := by
  let E := Finset.univ.filter (fun z : PairRecord f d m => P z ∧ z.source=i ∧ z.target=j)
  have hc F : (∑ z ∈ E.filter (fun z => occupiedLeadingIndex z=F),ρ z.1 z.2.1) ≤ B := by
    simpa only [E,Finset.filter_filter] using hcard i j F
  have h := weighted_fourier_sum E occupiedLeadingIndex (fun z => a z.1 z.2.1) (fun z => ρ z.1 z.2.1) (fun z => hρ _ _) hc
  simp only [occupiedLeadingSector,←Finset.sum_filter]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ ((Finset.sum_nonneg (fun z _ => (hρ z.1 z.2.1).le)).trans (hc (fun _ _ => 0)))
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (mass_le_weight_sq z) (div_nonneg (sq_nonneg _) (hρ _ _).le)

private theorem leading_frobenius {d m : ℕ} (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (B : ℝ) (ρ : f.support → f.support → ℝ) (hρ : ∀t u,0<ρ t u)
    (hcard : ∀ i j F, (∑ z ∈ Finset.univ.filter (fun z : PairRecord f d m =>
      (P z ∧ z.source=i ∧ z.target=j) ∧ occupiedLeadingIndex z=F),ρ z.1 z.2.1) ≤ B) :
    (∫v,frobInner (occupiedLeadingSector f a P v) (occupiedLeadingSector f a P v) ∂gaussianSample d m) ≤
      B*(∑ t,∑ u,(a t u)^2/ρ t u*∑ L, if P ⟨t,u,L⟩ then ∫ v,L.weight v^2 ∂gaussianSample d m else 0) := by
  let A := occupiedLeadingSector f a P
  let W := fun z : PairRecord f d m => ((a z.1 z.2.1)^2/ρ z.1 z.2.1)*(∫ v,z.2.2.weight v^2 ∂gaussianSample d m)
  have hE : (∫ v, frobInner (A v) (A v) ∂gaussianSample d m) =
      ∑ i,∑ j,(∫ v,(A v i j)^2 ∂gaussianSample d m) := by
    simp only [frobInner_eq_sum,←sq]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => ((leading_poly f a P i j).pow 2).integrable))
    · intro i _
      exact integrable_finsetSum _ (fun j _ => ((leading_poly f a P i j).pow 2).integrable)
  apply hE.le.trans ((Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => leading_entry_energy f a P B ρ hρ hcard i j))).trans_eq ?_)
  change (∑ i,∑ j,(B:ℝ)*∑ z : PairRecord f d m, if P z ∧ z.source=i ∧ z.target=j then W z else 0) = _
  simp_rw [←Finset.mul_sum]
  congr 1
  let K := fun (i j : Fin d) (z : PairRecord f d m) => if P z ∧ z.source=i ∧ z.target=j then W z else 0
  change (∑ i, ∑ j, ∑ z,K i j z)=_
  have hswap : (∑ i, ∑ j,∑ z,K i j z) = ∑ z,∑ i,∑ j,K i j z := by
    calc _ = ∑ i, ∑ z,∑ j,K i j z := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
         _ = _ := Finset.sum_comm
  rw [hswap]
  have h (z : PairRecord f d m) :
      (∑ i,∑ j,K i j z) = if P z then W z else 0 := by
    dsimp only [K]
    by_cases hp : P z
    · simp only [hp,true_and,ite_and]
      simp
    · simp [hp]
  simp_rw [h]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L _
  dsimp only [W]
  split_ifs <;> simp

variable {d m h k : ℕ} {γ : ℝ}

theorem occupied_weighted_self_energy_of_price (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2≤(f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k)
    {U : ℝ} (hprice : ∀ t u : f.support,
      (625*(t.val.cost:ℝ)*u.val.cost/m)^h*(9*(t.val.cost:ℝ)*u.val.cost/d)^k ≤
        U*(t.val.cost:ℝ)^2*(u.val.cost:ℝ)^2) :
    (∑ t,∑ u,(a t u)^2/(orbitPrice t.val*orbitPrice u.val)*∑ L, if P ⟨t,u,L⟩ then ∫ v,L.weight v^2 ∂gaussianSample d m else 0) ≤
      (d:ℝ)*U*(FiniteForcing.costMoment γ f)^2 := by
  let Z (w : DerivationTree) := (Cactus.encode w).toShape.hermiteNorm d*backtrackPowerFactor (Cactus.encode w) d m
  let W (t : f.support) := γ^t.val.cost * (f t.val)^2*(t.val.cost:ℝ)^2
  have hW : ∑ t,W t = FiniteForcing.costMoment γ f :=
    Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
  have hnorm (w : DerivationTree) : Z w=orbitPrice w*γ^w.cost := by
    rw [show Z w =_ from encode_norm_mul_backtrackPower w hd hcal,orbitPrice,div_pow]
    ring
  have horb (t u : f.support) : 0 < orbitPrice t.val*orbitPrice u.val := mul_pos (orbitPrice_pos _) (orbitPrice_pos _)
  calc _ ≤ ∑ t, ∑ u, ((d:ℝ)*U)*(W t*W u) := by
         refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => ?_
         let q := (625*(t.val.cost:ℝ)*u.val.cost/m)^h*(9*(t.val.cost:ℝ)*u.val.cost/d)^k
         have hs := asymmetric_pair_energy (h:=h) (k:=k) hd hm t.val u.val (fun L => P ⟨t,u,L⟩)
           (fun L hL => hP ⟨t,u,L⟩ hL)
         have h0 : 0≤(a t u)^2/(orbitPrice t.val*orbitPrice u.val) := div_nonneg (sq_nonneg _) (horb t u).le
         have hc : (a t u)^2/(orbitPrice t.val*orbitPrice u.val)*(Z t.val*Z u.val) ≤
             γ^t.val.cost*(f t.val)^2*(γ^u.val.cost*(f u.val)^2) := by
           rw [hnorm,hnorm]
           calc _ = (a t u)^2*(γ^t.val.cost*γ^u.val.cost) := by
                      field_simp [(orbitPrice_pos _).ne',(orbitPrice_pos _).ne']
                _ ≤ _ := (mul_le_mul_of_nonneg_right (ha t u) (by positivity)).trans_eq (by ring)
         apply (mul_le_mul_of_nonneg_left hs h0).trans
         calc _ = (d:ℝ)*((a t u)^2/(orbitPrice t.val*orbitPrice u.val)*(Z t.val*Z u.val))*q := by
                    dsimp only [Z,q]; ring
              _ ≤ (d:ℝ)*(γ^t.val.cost*(f t.val)^2*(γ^u.val.cost*(f u.val)^2))*
                      (U*(t.val.cost:ℝ)^2*(u.val.cost:ℝ)^2) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) (hprice t u)
                      (by dsimp [q]; positivity) (by positivity)
              _ = _ := by dsimp only [W]; ring
       _ = (d:ℝ)*U*(FiniteForcing.costMoment γ f)^2 := by
         simp_rw [←Finset.mul_sum,←Finset.sum_mul,hW]
         ring

theorem occupied_leading_energy_of_price (hd : 0< d) (hm : 0 < m) (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ) (hf : ∀ t∈f.support,Cactus.Proper t)
    (a : f.support → f.support → ℝ) (ha : ∀ t u,(a t u)^2≤(f t.val*f u.val)^2)
    (P : PairRecord f d m → Prop) (hP : ∀ z,P z → rowRepeats z.2.2=h ∧ circleRepeats z.2.2=k)
    {U : ℝ} (hprice : ∀ t u : f.support,
      (625*(t.val.cost:ℝ)*u.val.cost/m)^h*(9*(t.val.cost:ℝ)*u.val.cost/d)^k ≤
        U*(t.val.cost:ℝ)^2*(u.val.cost:ℝ)^2) :
    (∫ v, frobInner (occupiedLeadingSector f a P v) (occupiedLeadingSector f a P v) ∂gaussianSample d m) ≤
      ((3:ℝ)^(8*h)*32*2^(4*(k+3)))*((d:ℝ)*U*(FiniteForcing.costMoment γ f)^2) := by
  let B := (3:ℝ)^(8*h)*32*2^(4*(k+3))
  apply (leading_frobenius f a P B (fun t u => orbitPrice t.val*orbitPrice u.val) (fun t u=>mul_pos (orbitPrice_pos _) (orbitPrice_pos _))
    (occupied_leading_orbit_fiber f hf P h k hP)).trans
  exact mul_le_mul_of_nonneg_left (occupied_weighted_self_energy_of_price hd hm hg hcal f a ha P hP hprice) (by dsimp [B]; positivity)

end EllipsoidFitting.Roadmap.FirstFluctuation

end
