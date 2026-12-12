import roadmap.critical_pair_mask_fourth
import roadmap.critical_visible_contractions
import roadmap.critical_window_first_contacts
import roadmap.critical_occupied_two_rows
import roadmap.critical_escape_centered_head_payment
import roadmap.critical_single_column_diagonal_sum
import roadmap.critical_window_construction
import roadmap.gaussian_poincare

/-!
# Poincare reductions

This module collects the following parts, each in its own section:

- `critical_window_contracted_contacts`: Off-diagonal and multiply contracted contacts at the first location
- `first_collision_attempt`: Row-deletion estimates for the first collision trace
- `poincare_reductions`: Poincaré reductions of the upper empirical-energy variances
-/

/-! ## `critical_window_contracted_contacts` -/

section

/-! # Off-diagonal and multiply contracted contacts at the first location

The two unresolved fields use the original signed amplitudes on one Gaussian
sample. The comparison permits every fixed positive share of the critical radius. -/

open Filter Topology MeasureTheory Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap
open EllipsoidFitting.Graph BipartiteShape HorizontalJoin Quantitative ProperRecursion OriginalEstimatesProof
namespace FirstFluctuation

noncomputable def firstReducedContacts {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  firstSingleColumnOffdiag ε f v + firstHigherOccupiedContractions ε f v

open private occupiedMask occupied_repeats from roadmap.critical_occupied

/-- The trace of the reduced contact field contains only the higher
contractions. Split it according to the number of shared columns in
addition to the mandatory glue. -/
theorem trace_firstReducedContacts {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) :
    (firstReducedContacts ε f v).trace =
      (∑ i, diagonalHigherSector f (terminalAmplitude (d:=d) ε f)
        (fun z => occupiedMask z ∧ circleRepeats z.2.2=1) v i) +
      ∑ i, diagonalHigherSector f (terminalAmplitude (d:=d) ε f)
        (fun z => occupiedMask z ∧ 2≤ circleRepeats z.2.2) v i := by
  simp only [Matrix.trace,Matrix.diag,firstReducedContacts,Matrix.add_apply,
    firstSingleColumnOffdiag_apply_self,zero_add,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [firstHigherOccupiedContractions,diagonalHigherSector,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : occupiedMask z
  · have hh := (occupied_repeats z h).2
    rcases (show circleRepeats z.2.2=1 ∨ 2≤ circleRepeats z.2.2 by omega) with h₁|h₂
    · simp [h,h₁]
    · simp [h,h₂,show circleRepeats z.2.2≠1 by omega]
  · simp [h]

open ShortCollision (markedTreeCutoff firstPairMultiplier eventually_short_tree_capped)
open private singleContact from roadmap.critical_single_column_diagonal_sum
open private cell_cost_energy_of_weighted_price from roadmap.critical_nonback_cost_contact
open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open private terminalAmplitude_sq from roadmap.critical_nonback_geometry_deep

/-- After subtracting the occupied diagonal with at least two additional
columns, the reduced first collision has trace second moment `O(S)`. -/
theorem calibrated_reduced_trace_sub_two_extra {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop, let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      (∫ v, ((firstReducedContacts ε f v).trace -
        ∑i,diagonalHigherSector f (terminalAmplitude (d:=d) ε f)
          (fun z => occupiedMask z ∧ 2≤ circleRepeats z.2.2) v i)^2 ∂gaussianSample d (m d))≤ C*(S:ℝ) := by
  obtain ⟨C,hC,H⟩ := calibrated_diagonal_one_extra_trace_second hε hu hs fam
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with d hd S f
  simp_rw [trace_firstReducedContacts,add_sub_cancel_right]
  exact hd (terminalAmplitude (d:=d) ε f) _ (terminalAmplitude_sq (d:=d) ε f)
    (fun z hz => ⟨(occupied_repeats z hz.1).1,hz.2⟩)

/-- Removing the higher occupied diagonal with at least three extra shared
columns leaves an ordinary trace second moment of order `d+S`. -/
theorem calibrated_reduced_trace_sub_three_extra {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      (∫v, ((firstReducedContacts ε f v).trace -
        ∑i,diagonalHigherSector f (terminalAmplitude (d:=d) ε f)
          (fun z => occupiedMask z ∧ 3≤ circleRepeats z.2.2) v i)^2 ∂gaussianSample d (m d))≤ C*((d:ℝ)+S) := by
  obtain ⟨A,hA,H₁⟩ := calibrated_diagonal_one_extra_trace_second hε hu hs fam
  obtain ⟨B,hB,H₂⟩ := calibrated_two_extra_higher_trace_second hε hu hs fam
  refine ⟨2*(A+B),by positivity,?_⟩
  filter_upwards [H₁,H₂] with d h1 h2 S f
  let a := terminalAmplitude (d:=d) ε f
  let X := fun k (v : Fin (m d) → Fin d → ℝ) => ∑i,diagonalHigherSector f a
    (fun z => occupiedMask z ∧ circleRepeats z.2.2=k) v i
  let T := fun k (v : Fin (m d) → Fin d → ℝ) => ∑i,diagonalHigherSector f a
    (fun z => occupiedMask z ∧ k≤ circleRepeats z.2.2) v i
  have split (v) : T 2 v=X 2 v+T 3 v := by
    dsimp only [X,T,diagonalHigherSector]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : circleRepeats z.2.2=2
    · simp [h]
    · by_cases hl : 2≤ circleRepeats z.2.2
      · simp [h,hl,show 3≤ circleRepeats z.2.2 by omega]
      · simp [h,hl,show ¬3≤ circleRepeats z.2.2 by omega]
  have he (v) : (firstReducedContacts ε f v).trace - T 3 v = X 1 v + X 2 v := by
    rw [trace_firstReducedContacts]
    change X 1 v+T 2 v-T 3 v=_
    rw [split]
    ring
  change (∫v, ((firstReducedContacts ε f v).trace-T 3 v)^2 ∂gaussianSample d (m d))≤_
  simp_rw [he]
  let μ := gaussianSample d (m d)
  have hI k : Integrable (fun v => (X k v)^2) μ :=
    ((diagonalHigherTrace_isPolyFn f a (fun z => occupiedMask z ∧ circleRepeats z.2.2=k)).pow 2).integrable
  have hbound (v) : (X 1 v+X 2 v)^2≤2*((X 1 v)^2+(X 2 v)^2) := by nlinarith only [sq_nonneg (X 1 v-X 2 v)]
  apply (integral_mono_of_nonneg (ae_of_all μ (fun v => sq_nonneg _))
    (((hI 1).add (hI 2)).const_mul 2) (ae_of_all μ hbound)).trans
  rw [integral_const_mul]
  change 2*(∫v, (X 1 v)^2+(X 2 v)^2 ∂μ)≤_
  rw [integral_add (hI 1) (hI 2)]
  have hX₁ : (∫v,(X 1 v)^2 ∂μ)≤ A*S :=
    h1 a _ (terminalAmplitude_sq (d:=d) ε f) (fun z hz => ⟨(occupied_repeats z hz.1).1,hz.2⟩)
  have hX₂ : (∫v,(X 2 v)^2 ∂μ)≤ B*d :=
    h2 a _ (terminalAmplitude_sq (d:=d) ε f) (fun z hz => ⟨(occupied_repeats z hz.1).1,hz.2,hz.1.1.2⟩)
  nlinarith only [hX₁,hX₂,mul_nonneg hA (Nat.cast_nonneg d),mul_nonneg hB (Nat.cast_nonneg S)]

open private terminalGlue multipleGlue singleGlue from roadmap.critical_occupied_leading_energy

private theorem zero_glue_trace {d m : ℕ} (f : DerivationTree →₀ ℝ) (a : f.support → f.support → ℝ)
    (P : PairRecord f d m → Prop) (hp : ∀z,P z → circleRepeats z.2.2=0) (n : Fin 3) (v : Fin m → Fin d → ℝ) :
    (glueSector f a P n v).trace=0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro z _
  apply ite_eq_right
  rintro ⟨hz,hl,hr⟩
  have h := diagonal_circleRepeats_pos z (hl.trans hr.symm)
  rw [hp z hz] at h
  exact h.false

/-- All the glue-only branches vanish on the trace, before averaging. -/
theorem remainingPaidContacts_trace {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    (remainingPaidContacts ε f v).trace=(firstContactFields ε f v 0).trace+(firstContactFields ε f v 1).trace := by
  let a := terminalAmplitude (d:=d) ε f
  have he := congrArg Matrix.trace (paid_sub_full_contacts ε f v)
  rw [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_add,Matrix.trace_add,Matrix.trace_add,Matrix.trace_sub,
    zero_glue_trace f a terminalGlue (fun _ h => h.2.1) 2 v,
    zero_glue_trace f a singleGlue (fun _ h => h.2.1.1) 0 v,
    zero_glue_trace f a multipleGlue (fun _ h => h.1.2.1) 0 v] at he
  linarith only [he]

/-- Signed diagonal contribution of the original capped-minus-short pairs that
erase every Hermite degree on at least one marked sample row. -/
noncomputable def firstErasedRowTrace {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) : ℝ :=
  ∑i,diagonalContractionSector f (terminalAmplitude (d:=d) ε f)
    (fun z => occupiedMask z ∧ 3≤ circleRepeats z.2.2) (fun z K => ¬MarkedRowsVisible z K) v i

/-- All other parts of the reduced collision have ordinary trace second moment O(d+S). -/
theorem calibrated_reduced_trace_sub_erased_rows {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      (∫v,((firstReducedContacts ε f v).trace-firstErasedRowTrace ε f v)^2 ∂gaussianSample d (m d))≤ C*((d:ℝ)+S) := by
  obtain ⟨A,hA,H₁⟩ := calibrated_reduced_trace_sub_three_extra hε hu hs fam
  obtain ⟨B,hB,H₂⟩ := calibrated_higher_trace_sub_erased_rows hε hu hs fam
  refine ⟨2*(A+B),by positivity,?_⟩
  filter_upwards [H₁,H₂] with d h₁ h₂ S f
  let μ := gaussianSample d (m d)
  let a := terminalAmplitude (d:=d) ε f
  let P := fun z : PairRecord f d (m d) => occupiedMask z ∧ 3≤ circleRepeats z.2.2
  let U := fun v : Fin (m d) → Fin d → ℝ => (firstReducedContacts ε f v).trace
  let V := fun v => ∑i,diagonalHigherSector f a P v i
  let W := firstErasedRowTrace (d:=d) (m:=m d) ε f
  have pu : IsPolyFn U := by
    simp only [U,trace_firstReducedContacts]
    exact (diagonalHigherTrace_isPolyFn f a _).add (diagonalHigherTrace_isPolyFn f a _)
  have pv : IsPolyFn V := diagonalHigherTrace_isPolyFn f a P
  have pw : IsPolyFn W := IsPolyFn.sum _ fun i _ => diagonalContractionSector_poly f a P _ i
  have i₁ : Integrable (fun v => (U v-V v)^2) μ := by
    simpa only [sub_eq_add_neg,neg_one_mul] using ((pu.add (pv.smul (-1))).pow 2).integrable
  have i₂ : Integrable (fun v => (V v-W v)^2) μ := by
    simpa only [sub_eq_add_neg,neg_one_mul] using ((pv.add (pw.smul (-1))).pow 2).integrable
  have pt v : (U v-W v)^2≤2*((U v-V v)^2+(V v-W v)^2) := by nlinarith only [sq_nonneg (U v-2*V v+W v)]
  apply (integral_mono_of_nonneg (ae_of_all μ fun _ => sq_nonneg _) ((i₁.add i₂).const_mul 2) (ae_of_all μ pt)).trans
  rw [integral_const_mul]
  change 2*(∫v,(U v-V v)^2+(V v-W v)^2 ∂μ)≤_
  rw [integral_add i₁ i₂]
  have hv : (∫v,(V v-W v)^2 ∂μ)≤ B*d := h₂ a P (terminalAmplitude_sq (d:=d) ε f) (fun z hz => ⟨(occupied_repeats z hz.1).1,hz.2⟩)
  change (∫v,(U v-V v)^2 ∂μ)≤ A*((d:ℝ)+S) at h₁
  nlinarith only [h₁,hv,mul_nonneg hB (Nat.cast_nonneg S : (0:ℝ)≤ S)]

/-- Above a tree cost `T`, the exact price `9tu/d` of a single extra shared
column uses only one of the two available powers of each tree cost. The
second powers give an extra factor `1/(T+1)` in the squared Frobenius norm. -/
theorem single_column_large_cost_second_moment {d m T : ℕ} {γ : ℝ}
    (hd : 0 < d) (hm : 0 < m) (hg : 0 ≤ γ) (hcal : (m:ℝ)/(d:ℝ)^2 = γ/2)
    (f : DerivationTree →₀ ℝ) (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (a : f.support → f.support → ℝ) (ha : ∀ t u, (a t u)^2 ≤ (f t.val*f u.val)^2)
    (hlong : ∀ t u : f.support, t.val.cost ≤ T → u.val.cost ≤ T → a t u = 0)
    (P : PairRecord f d m → Prop)
    (hP : ∀ z, P z → cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=1) :
    (∫ v, frobInner (pairSector f a P v) (pairSector f a P v) ∂gaussianSample d m) ≤
      (32*2^16*9:ℝ)*(FiniteForcing.costMoment γ f)^2/((T:ℝ)+1) := by
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hT : 0 < (T:ℝ)+1 := by positivity
  apply (cell_cost_energy_of_weighted_price hd hm hg hcal f hf a P hP
    (U := 9/((d:ℝ)*((T:ℝ)+1))) ?_).trans_eq
  · norm_num only [Nat.reduceMul,Nat.reduceAdd]
    field_simp
    <;> ring
  · intro t u
    simp only [pow_zero,one_mul,pow_one]
    by_cases hz : a t u = 0
    · rw [hz,zero_pow (by decide : 2≠0),zero_mul]
      positivity
    have ht := Nat.le_mul_of_pos_right t.val.cost u.val.cost_pos
    have hu := Nat.le_mul_of_pos_left u.val.cost t.val.cost_pos
    have hW : (T:ℝ)+1 ≤ (t.val.cost:ℝ)*u.val.cost := by
      exact_mod_cast (show T+1 ≤ t.val.cost*u.val.cost by
        by_contra! hn
        exact hz (hlong t u (by omega) (by omega)))
    apply mul_le_mul (ha t u) _ (by positivity) (sq_nonneg _)
    rw [show 9/((d:ℝ)*((T:ℝ)+1))*(t.val.cost:ℝ)^2*(u.val.cost:ℝ)^2 =
      9*((t.val.cost:ℝ)*u.val.cost)^2/((d:ℝ)*((T:ℝ)+1)) by ring]
    apply (le_div_iff₀ (mul_pos hd0 hT)).mpr
    calc _ = (9*(t.val.cost:ℝ)*u.val.cost)*((T:ℝ)+1) := by field_simp
         _ ≤ (9*(t.val.cost:ℝ)*u.val.cost)*((t.val.cost:ℝ)*u.val.cost) :=
             mul_le_mul_of_nonneg_left hW (by positivity)
         _ = _ := by ring

/-- The signed off-diagonal field at the first location has expected squared Frobenius
norm of order `1/log d` on both calibrated samples. -/
theorem calibrated_first_single_offdiag_second_moment {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      (∫ v : Fin (m d) → Fin d → ℝ, frobInner (firstSingleColumnOffdiag ε f v)
        (firstSingleColumnOffdiag ε f v) ∂gaussianSample d (m d)) ≤
          (32*2^16*9*300000000^2:ℝ)/((markedTreeCutoff (ε/16) d:ℝ)+1) := by
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,eventually_short_tree_capped hε hu]
    with d ⟨hd,hm,hb,_,_,hM⟩ hcap f
  let γ := aspect d (m d)
  have hsmall (t u : f.support) (ht : t.val.cost ≤ markedTreeCutoff (ε/16) d)
      (hu' : u.val.cost ≤ markedTreeCutoff (ε/16) d) :
      terminalAmplitude (d:=d) ε f t u = 0 := by
    simp [terminalAmplitude,firstPairMultiplier,ht,hu',hcap _ ht,hcap _ hu']
  apply (single_column_large_cost_second_moment hd (hd.trans_le hm) (γ:=γ)
    (by dsimp [γ,aspect]; positivity) (by dsimp [γ,aspect]; ring)
    f (retained_support_proper _ _ _ _ hb) (terminalAmplitude ε f)
    (terminalAmplitude_sq ε f) hsmall
    (fun z => singleContact z ∧ z.source≠z.target) (fun _ hz => hz.1.2)).trans
  have hg : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have hM0 : 0 ≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg fun _ _ => by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hM0 hM 2) (by positivity)) (by positivity)

open private pairSector_poly from roadmap.critical_nonback_geometry

/-- On either calibrated sample the full signed disjoint-row, one-extra-column
off-diagonal field has expected squared operator norm `O(d^(−1/100))`.
The native fourth moment pays for costs through `⌊d^(1/100)/8⌋`. The
second cost moment pays for the complementary labels in Frobenius norm. -/
theorem calibrated_first_single_offdiag_operator_second {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hs : ε ≤ 1/4) {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, let f := retainedWith ε b (witness hε hu).size d
      (∫ v : Fin (m d) → Fin d → ℝ, ‖firstSingleColumnOffdiag ε f v‖^2 ∂gaussianSample d (m d)) ≤
        C/(d:ℝ)^(1/100:ℝ) := by
  let B : ℝ := 32*2^16*9*300000000^2
  refine ⟨2*(3+8*B),by dsimp [B]; positivity,?_⟩
  have had : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) := by
    rcases fam with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (witness hε hu).endpointPrimalAdmissible
    · exact (witness hε hu).endpointDualAdmissible
  have hxlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [calibrated_backtrack_inputs hε hu hs fam,polynomialWitness.feedback_dimensions had,
    hxlim.eventually_ge_atTop ((2:ℝ)^440)] with d ⟨hd,hdm,hb,_,hv,hM⟩ hdim hbig f
  let x := (d:ℝ)^(1/100:ℝ)
  let T := ⌊x/8⌋₊
  let N := 2*T+1
  let γ := aspect d (m d)
  let μ := gaussianSample d (m d)
  let P := fun z : PairRecord f d (m d) => singleContact z ∧ z.source≠z.target
  let a := terminalAmplitude (d:=d) ε f
  let short := fun (t u : f.support) => t.val.cost ≤ T ∧ u.val.cost ≤ T
  let lo := fun (t u : f.support) => if short t u then a t u else 0
  let hi := fun (t u : f.support) => if short t u then 0 else a t u
  let L := pairSector f lo P
  let H := pairSector f hi P
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hg : 0 ≤ γ := by dsimp [γ,aspect]; positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2 = γ/2 := by dsimp [γ,aspect]; ring
  have hproper := retained_support_proper (b d) (degree ε d) (12*degree ε d+2) ((witness hε hu).size d) hb
  have hvar : VerticalTailVariance.orderedMass γ f ≤ 1 := by
    change leadingVariance γ (retained (b d) (degree ε d) (12*degree ε d+2) ((witness hε hu).size d)) ≤ 1 at hv
    rw [retained_leadingVariance_eq _ _ _ _ hb] at hv
    exact hv
  have hx0 : 0 < x := Real.rpow_pos_of_pos hd0 _
  have hx : (8:ℝ) ≤ x := (show (8:ℝ) = 2^3 by norm_num).le.trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 3 ≤ 440)).trans hbig)
  have ht : (T:ℝ) ≤ x/8 := Nat.floor_le (by positivity)
  have ht' : x/8 < (T:ℝ)+1 := Nat.lt_floor_add_one _
  have hxd : x ≤ (d:ℝ) := (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1/100:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have hN : (N:ℝ) ≤ x := by dsimp [N]; push_cast; linarith only [ht,hx]
  have hNd : 2*N ≤ d := by
    exact_mod_cast (show 2*(N:ℝ) ≤ d by dsimp [N]; push_cast; linarith only [ht,hx,hxd])
  have hm : d^2 ≤ 8*m d := by
    exact_mod_cast (show (d:ℝ)^2 ≤ 8*(m d:ℝ) by linarith only [hdim.1])
  have ha t u : |a t u| ≤ |f t.val*f u.val| :=
    (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp (by simpa only [sq_abs] using terminalAmplitude_sq ε f t u)
  have hfour := truncated_pair_fourth_le hd (N:=N) (T:=T) (by dsimp [N];omega)
    hm hdim.2.1 (hNd.trans hdm) hNd hN hbig hg hcal.le f hproper hvar le_rfl a ha P (fun _ hz => hz.1.1)
  have hI (c : f.support → f.support → ℝ) (j : ℕ) := integrable_polynomial_matrix_norm_pow
    (pairSector f c P) (pairSector_poly f c P) j
  have hfour' : ∫ v, ‖L v‖^4 ∂μ ≤ 2*(d:ℝ)^(-(1/4):ℝ) := by
    apply (integral_mono (hI lo 4) _ (fun v =>
      norm_four_mul_le_trace_mul_transpose (L v) (q:=1) (by decide))).trans hfour
    apply (IsPolyFn.trace_pow (fun i j => ?_) 2).integrable
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ (fun k _ => (pairSector_poly f lo P i k).mul (pairSector_poly f lo P j k))
  have hh := single_column_large_cost_second_moment (T:=T) hd (hd.trans_le hdm) hg hcal f hproper hi
    (fun t u => by
      by_cases h : short t u
      · simpa only [hi,h,ite_true,zero_pow (by decide : 2≠0)] using sq_nonneg (f t.val*f u.val)
      · simpa only [hi,h,ite_false,a] using terminalAmplitude_sq ε f t u)
    (fun t u ht hu => by simp [hi,short,ht,hu]) P (fun _ hz => hz.1.2)
  have hM0 : 0 ≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg fun _ _ => by positivity
  have hFI : Integrable (fun v => frobInner (H v) (H v)) μ := by
    simp only [frobInner_eq_sum,←sq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      ((pairSector_poly f hi P i j).pow 2).integrable))
  have hhigh : ∫ v, ‖H v‖^2 ∂μ ≤ 8*B/x := by
    apply ((integral_mono (hI hi 2) hFI
      (fun v => HorizontalJoin.ShortTrees.opNorm_sq_le_frobInner (H v))).trans hh).trans
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hM0 hM 2) (by positivity)) (by positivity)).trans
    change B/((T:ℝ)+1) ≤ 8*B/x
    rw [div_le_div_iff₀ (by positivity) hx0]
    have hB : 0 ≤ B := by dsimp [B]; positivity
    nlinarith only [mul_le_mul_of_nonneg_left (show x ≤ 8*((T:ℝ)+1) by linarith only [ht']) hB]
  have hd4 : (d:ℝ)^(-(1/4):ℝ)*x^2 ≤ 1 := by
    dsimp only [x]
    rw [← Real.rpow_mul_natCast hd0.le,← Real.rpow_add hd0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num)
  have hlow : ∫ v, ‖L v‖^2 ∂μ ≤ 3/x := by
    have hpoint (v) : ‖L v‖^2 ≤ 1/x+x*‖L v‖^4 := by
      have he : x*(1/x+x*‖L v‖^4)=1+(x*‖L v‖^2)^2 := by field_simp <;> ring
      apply (mul_le_mul_iff_right₀ hx0).mp
      rw [he]
      nlinarith only [sq_nonneg (x*‖L v‖^2-1),mul_nonneg hx0.le (sq_nonneg ‖L v‖)]
    apply (integral_mono (hI lo 2) (integrable_const (1/x) |>.add ((hI lo 4).const_mul x)) hpoint).trans
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) ((hI lo 4).const_mul x),integral_const,probReal_univ,
      one_smul,integral_const_mul]
    apply (add_le_add (le_refl (1/x)) (mul_le_mul_of_nonneg_left hfour' hx0.le)).trans
    apply (le_div_iff₀ hx0).mpr
    calc _ = 1+2*((d:ℝ)^(-(1/4):ℝ)*x^2) := by field_simp <;> ring
         _ ≤ 3 := by linarith only [hd4]
  have he (v : Fin (m d) → Fin d → ℝ) : firstSingleColumnOffdiag ε f v = L v+H v := by
    ext i j
    change pairSector f a P v i j = pairSector f lo P v i j + pairSector f hi P v i j
    simp only [pairSector,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hp : P z ∧ z.source=i ∧ z.target=j <;>
      by_cases ht : short z.1 z.2.1 <;> simp [hp,lo,hi,ht]
  have hp (v : Fin (m d) → Fin d → ℝ) : ‖firstSingleColumnOffdiag ε f v‖^2 ≤ 2*(‖L v‖^2+‖H v‖^2) := by
    rw [he]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    nlinarith only [sq_nonneg (‖L v‖-‖H v‖)]
  apply (integral_mono (hI a 2) (((hI lo 2).add (hI hi 2)).const_mul 2) hp).trans
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (hI lo 2) (hI hi 2)]
  exact (mul_le_mul_of_nonneg_left (add_le_add hlow hhigh) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

/-- The paid first collision agrees with the reduced signed field up to any
fixed share of a radius with positive power slack. -/
theorem calibrated_paid_reduced_contacts {ε η L : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) (hη : 0<η) (hL : 0< L) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖remainingPaidContacts ε f v - firstReducedContacts ε f v‖ ≤ (d:ℝ)^(-(1/2:ℝ)+η)/L) := by
  have hL' : 0<3*L := by positivity
  have hp := calibrated_paid_full_contact_good hε hu hs fam hη hL'
  have hd := calibrated_first_single_offdiag_good hε hu hs fam hη hL'
  have ho := calibrated_first_higher_occupied_good hε hu hs fam hη hL'
  apply ((hp.and hd).and ho).mono
  filter_upwards with d v h
  let f := retainedWith ε b (witness hε hu).size d
  let D := firstSingleColumn ε f v - firstSingleColumnOffdiag ε f v
  let O := firstContactFields ε f v 1 - firstHigherOccupiedContractions ε f v
  let B := remainingPaidContacts ε f v - (firstSingleColumn ε f v + firstContactFields ε f v 1)
  have he : remainingPaidContacts ε f v - firstReducedContacts ε f v = B+D+O := by
    dsimp only [firstReducedContacts,B,D,O]
    abel
  change ‖remainingPaidContacts ε f v - firstReducedContacts ε f v‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h.1.1 h.1.2)) h.2).trans_eq (by ring))

theorem calibrated_first_reduced_contacts {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖semicircleCollision f 1 v - firstReducedContacts ε f v‖ ≤ (d:ℝ)^(-(1/2:ℝ)+ε/8)/16) := by
  have h := calibrated_paid_reduced_contacts hε hu hs fam (by positivity : 0<ε/8) (by norm_num : (0:ℝ)<32)
  apply ((HorizontalTasks.calibrated_first_collision_core_good hε hu hs fam).and h).mono
  filter_upwards with d v h
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h.1 h.2).trans_eq (by ring))

open private secondaryBins secondaryBins_mem secondary_sum secondary from roadmap.critical_occupied_leading_energy
open private frob_poly_int trace_sq_le_dim_frob from roadmap.critical_diagonal_two_columns

/-- The untruncated trace of all disjoint-cell first-location contacts has
second moment O(d), including the common diagonal from one extra column. -/
theorem calibrated_first_disjoint_trace_second {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
      (∫v,(firstContactFields ε f v 0).trace^2 ∂gaussianSample d (m d))≤ C*d := by
  obtain ⟨C,hC,H⟩ := calibrated_disjoint_secondary_bin_energy hε hu hs fam
  let n := (secondaryBins.card:ℝ)
  let L := (32*2^16*9:ℝ)*300000000^2
  refine ⟨2*(L+n^2*C),by dsimp [L,n];positivity,?_⟩
  filter_upwards [H,calibrated_backtrack_inputs hε hu hs fam] with d HD ⟨hd,hm,hz,_,_,hM⟩ f
  let μ := gaussianSample d (m d)
  let a := terminalAmplitude (d:=d) ε f
  let U := firstSingleColumn (d:=d) (m:=m d) ε f
  let Q := fun (w : ℕ×ℕ) (z : PairRecord f d (m d)) => secondary z ∧ rowRepeats z.2.2=w.1 ∧ circleRepeats z.2.2=w.2
  let A := fun w => pairSector f a (Q w)
  have hd₀ : (0:ℝ)< d := by exact_mod_cast hd
  have hd₁ : (1:ℝ)≤ d := by exact_mod_cast hd
  have hm₀ := hd.trans_le hm
  have fInt (P : PairRecord f d (m d) → Prop) : Integrable (fun v => frobInner (pairSector f a P v) (pairSector f a P v)) μ :=
    frob_poly_int (pairSector_poly f a P)
  have trBound (P : PairRecord f d (m d) → Prop) :
      (∫v,(pairSector f a P v).trace^2 ∂μ)≤(d:ℝ)*∫v,frobInner (pairSector f a P v) (pairSector f a P v) ∂μ := by
    rw [←integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all μ fun v => sq_nonneg _) ((fInt P).const_mul _) (ae_of_all μ fun v => trace_sq_le_dim_frob _)
  have trI (P : PairRecord f d (m d) → Prop) : Integrable (fun v => (pairSector f a P v).trace^2) μ :=
    ((IsPolyFn.sum Finset.univ (fun i _ => pairSector_poly f a P i i)).pow 2).integrable
  have short : (∫v,(U v).trace^2 ∂μ)≤ d*L := by
    let γ := aspect d (m d)
    let P := fun z : PairRecord f d (m d) => terminalNonback z ∧ cellsDisjoint z.2.2 ∧ rowRepeats z.2.2=0 ∧ circleRepeats z.2.2=1
    have hg : 0≤γ := by dsimp [γ,aspect];positivity
    have hmom : 0≤ FiniteForcing.costMoment γ f := Finset.sum_nonneg fun _ _ => by positivity
    have he := single_column_large_cost_second_moment (T:=0) hd hm₀ (by dsimp [γ,aspect];positivity : 0≤γ)
      (by dsimp [γ,aspect];ring) f (retained_support_proper _ _ _ _ hz) a (terminalAmplitude_sq (d:=d) ε f)
      (fun t _ ht _ => False.elim (Nat.not_lt_of_ge ht t.val.cost_pos)) P (fun _ h => h.2)
    apply (trBound P).trans
    apply mul_le_mul_of_nonneg_left _ hd₀.le
    simp only [Nat.cast_zero,zero_add,div_one] at he
    exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmom hM 2) (by norm_num))
  have each w (hw : w∈secondaryBins) : (∫v,(A w v).trace^2 ∂μ)≤ C := by
    obtain ⟨h,k,t⟩ := secondaryBins_mem.mp hw
    have hh := HD w.1 w.2 a (Q w) h k t (terminalAmplitude_sq (d:=d) ε f) (fun z h => ⟨h.1.1.2.1,h.2⟩)
    apply (trBound (Q w)).trans
    exact (mul_le_mul_of_nonneg_left hh hd₀.le).trans_eq (by field_simp)
  have sum (v) : (firstContactFields ε f v 0).trace=(U v).trace+∑w∈secondaryBins,(A w v).trace := by
    have he := congrArg Matrix.trace (first_disjoint_sub_single ε f v)
    rw [Matrix.trace_sub,secondary_sum f a secondary (fun z hz => by
      obtain h := HorizontalTasks.contact_core_disjoint_counts z hz.1.1 hz.1.2.1 hz.1.2.2
      rw [secondaryBins_mem]
      simp only [Finset.mem_Icc] at h
      have := hz.2
      omega),Matrix.trace_sum] at he
    exact (sub_eq_iff_eq_add').mp he
  have pt v : (firstContactFields ε f v 0).trace^2≤2*((U v).trace^2+n*∑w∈secondaryBins,(A w v).trace^2) := by
    rw [sum]
    have h := sq_sum_le_card_mul_sum_sq (s:=secondaryBins) (f:=fun w => (A w v).trace)
    change _ ≤ n*_ at h
    nlinarith only [h,sq_nonneg ((U v).trace-∑w∈secondaryBins,(A w v).trace)]
  have uI : Integrable (fun v => (U v).trace^2) μ := trI _
  have ints := integrable_finsetSum secondaryBins (fun w _ => trI (Q w))
  apply (integral_mono_of_nonneg (ae_of_all μ fun _ => sq_nonneg _) ((uI.add (ints.const_mul n)).const_mul 2) (ae_of_all μ pt)).trans
  rw [integral_const_mul]
  change 2*(∫v,(U v).trace^2+n*∑w∈secondaryBins,(A w v).trace^2 ∂μ)≤_
  rw [integral_add uI (ints.const_mul n),integral_const_mul,integral_finsetSum secondaryBins (fun w _ => trI (Q w))]
  have hs' : (∑w∈secondaryBins,∫v,(A w v).trace^2 ∂μ)≤ n*C := (Finset.sum_le_sum each).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
  have n₀ : 0≤ n := Nat.cast_nonneg _
  nlinarith only [short,mul_le_mul_of_nonneg_left hs' n₀,mul_le_mul_of_nonneg_right hd₁ (mul_nonneg (sq_nonneg n) hC)]


open private diagonal_higher_from_pair from roadmap.critical_diagonal_two_columns

/-- The first paid-contact trace differs from the contribution of fully erased
marked rows by an ordinary second moment of order d+S, uniformly at the two
calibrated sample sizes. -/
theorem calibrated_paid_trace_sub_erased_rows {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let S := (witness hε hu).size d
      let f := retainedWith ε b (witness hε hu).size d
      (∫v,((remainingPaidContacts ε f v).trace-firstErasedRowTrace ε f v)^2 ∂gaussianSample d (m d))≤ C*((d:ℝ)+S) := by
  obtain ⟨T,hT,HT⟩ := calibrated_reduced_trace_sub_erased_rows hε hu hs fam
  obtain ⟨F,hF,HF⟩ := calibrated_first_disjoint_trace_second hε hu hs fam
  obtain ⟨B,hB,HB⟩ := calibrated_occupied_leading_energy hε hu hs fam
  obtain ⟨E,hE,HE⟩ := calibrated_single_occupied_energy hε hu hs fam
  refine ⟨4*(T+F+B+E),by positivity,?_⟩
  filter_upwards [HT,HF,HB,HE,eventually_ge_atTop 1] with d ht hf hb he hd S f
  let μ := gaussianSample d (m d)
  let a := terminalAmplitude (d:=d) ε f
  let X := fun v : Fin (m d) → Fin d → ℝ => (firstReducedContacts ε f v).trace-firstErasedRowTrace ε f v
  let D := fun v : Fin (m d) → Fin d → ℝ => (firstContactFields ε f v 0).trace
  let L := occupiedLeadingSector (d:=d) (m:=m d) f a occupiedMask
  let M := singleOccupiedSector (d:=d) (m:=m d) f a occupiedMask
  have eqn (v : Fin (m d) → Fin d → ℝ) :
      (remainingPaidContacts ε f v).trace-firstErasedRowTrace ε f v = X v+D v+(L v).trace+(M v).trace := by
    have hh := diagonal_higher_from_pair f a occupiedMask v
    have hred : (firstReducedContacts ε f v).trace=∑i,diagonalHigherSector f a occupiedMask v i := by
      simp only [firstReducedContacts,Matrix.trace,Matrix.diag,Matrix.add_apply,firstSingleColumnOffdiag_apply_self,zero_add]
      rfl
    rw [remainingPaidContacts_trace]
    change D v+(pairSector f a occupiedMask v).trace-firstErasedRowTrace ε f v =
      ((firstReducedContacts ε f v).trace-firstErasedRowTrace ε f v)+D v+(L v).trace+(M v).trace
    rw [hred,hh]
    dsimp only [L,M]
    ring
  have pu : IsPolyFn (fun v : Fin (m d) → Fin d → ℝ => (firstReducedContacts ε f v).trace) := by
    simp only [trace_firstReducedContacts]
    exact (diagonalHigherTrace_isPolyFn f a _).add (diagonalHigherTrace_isPolyFn f a _)
  have pw : IsPolyFn (firstErasedRowTrace (d:=d) (m:=m d) ε f) := IsPolyFn.sum _ fun i _ => diagonalContractionSector_poly f a _ _ i
  have xi : Integrable (fun v => (X v)^2) μ := by
    simpa only [X,sub_eq_add_neg,neg_one_mul] using ((pu.add (pw.smul (-1))).pow 2).integrable
  have di : Integrable (fun v => (D v)^2) μ := ((IsPolyFn.sum Finset.univ fun i _ => pairSector_poly f a _ i i).pow 2).integrable
  have li : Integrable (fun v => (d:ℝ)*frobInner (L v) (L v)) μ := (frob_poly_int (leading_poly f a occupiedMask)).const_mul (d:ℝ)
  have mi : Integrable (fun v => (d:ℝ)*frobInner (M v) (M v)) μ := (frob_poly_int (single_occupied_poly f a occupiedMask)).const_mul (d:ℝ)
  have pt (v) : ((remainingPaidContacts ε f v).trace-firstErasedRowTrace ε f v)^2 ≤
      4*((X v)^2+(D v)^2+(d:ℝ)*frobInner (L v) (L v)+(d:ℝ)*frobInner (M v) (M v)) := by
    rw [eqn]
    have H := trace_sq_le_dim_frob (L v)
    have G := trace_sq_le_dim_frob (M v)
    nlinarith only [H,G,sq_nonneg (X v-D v),sq_nonneg (X v-(L v).trace),sq_nonneg (X v-(M v).trace),
      sq_nonneg (D v-(L v).trace),sq_nonneg (D v-(M v).trace),sq_nonneg ((L v).trace-(M v).trace)]
  apply (integral_mono_of_nonneg (ae_of_all μ fun _ => sq_nonneg _) ((((xi.add di).add li).add mi).const_mul 4) (ae_of_all μ pt)).trans
  rw [integral_const_mul]
  change 4*(∫v,(((X v)^2+(D v)^2)+(d:ℝ)*frobInner (L v) (L v))+(d:ℝ)*frobInner (M v) (M v) ∂μ)≤_
  rw [integral_add (f:=fun v => ((X v)^2+(D v)^2)+(d:ℝ)*frobInner (L v) (L v)) (g:=fun v => (d:ℝ)*frobInner (M v) (M v)) ((xi.add di).add li) mi,
    integral_add (f:=fun v => (X v)^2+(D v)^2) (g:=fun v => (d:ℝ)*frobInner (L v) (L v)) (xi.add di) li,
    integral_add xi di,integral_const_mul,integral_const_mul]
  have hd₁ : (1:ℝ)≤ d := by exact_mod_cast hd
  have l : (∫v,frobInner (L v) (L v) ∂μ)≤ B :=
    (hb a occupiedMask (terminalAmplitude_sq (d:=d) ε f) occupied_repeats).trans (div_le_self hB (one_le_pow₀ hd₁))
  have e : (∫v,frobInner (M v) (M v) ∂μ)≤ E :=
    (he a occupiedMask (terminalAmplitude_sq (d:=d) ε f) occupied_repeats).trans (div_le_self hE hd₁)
  change (∫v,(X v)^2 ∂μ)≤ T*((d:ℝ)+S) at ht
  change (∫v,(D v)^2 ∂μ)≤ F*d at hf
  have hS : (0:ℝ)≤ S := Nat.cast_nonneg _
  nlinarith only [ht,hf,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg d),mul_le_mul_of_nonneg_left e (Nat.cast_nonneg d),
    mul_nonneg hF hS,mul_nonneg hB hS,mul_nonneg hE hS]


open scoped ENNReal
open HorizontalTasks (calibrated_collision_core_error collisionCore)

private theorem clipped_square_with_exception {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (V : Set Ω) {r cap p : ℝ} (hr : 0≤ r) (hp : 0≤ p) (hY : Integrable (fun x => (Y x)^2) μ)
    (hV : μ V ≤ ENNReal.ofReal p) (good : ∀x∉V, |X x-Y x|≤ r) :
    (∫x,min ((X x)^2) (cap^2) ∂μ)≤2*(∫x,(Y x)^2 ∂μ)+2*r^2+cap^2*p := by
  let E := toMeasurable μ V
  have hm : MeasurableSet E := measurableSet_toMeasurable ..
  have hspec : μ.real E≤ p := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hV
    simpa only [E,Measure.real,measure_toMeasurable,ENNReal.toReal_ofReal hp] using h
  have hii := (integrable_const (μ:=μ) (cap^2)).indicator hm
  have pt (x) : min ((X x)^2) (cap^2) ≤ 2*(Y x)^2+2*r^2+E.indicator (fun _ => cap^2) x := by
    by_cases hx : x∈E
    · rw [Set.indicator_of_mem hx]
      exact (min_le_right ..).trans (by nlinarith only [sq_nonneg (Y x),sq_nonneg r])
    · rw [Set.indicator_of_notMem hx,add_zero]
      have h := good x (fun hy => hx (subset_toMeasurable μ V hy))
      have hh := sq_le_sq₀ (abs_nonneg (X x-Y x)) hr
      have hsq := hh.mpr h
      rw [sq_abs] at hsq
      exact (min_le_left ..).trans (by nlinarith only [hsq,sq_nonneg (X x-2*Y x)])
  apply (integral_mono_of_nonneg (ae_of_all μ fun _ => le_min (sq_nonneg _) (sq_nonneg _))
    (((hY.const_mul 2).add (integrable_const _)).add hii) (ae_of_all μ pt)).trans
  change (∫x, (2*(Y x)^2+2*r^2)+E.indicator (fun _ => cap^2) x ∂μ)≤_
  rw [integral_add (f:=fun x => 2*(Y x)^2+2*r^2) (g:=E.indicator (fun _ => cap^2)) ((hY.const_mul 2).add (integrable_const _)) hii,
    integral_add (f:=fun x => 2*(Y x)^2) (g:=fun _ => 2*r^2) (hY.const_mul 2) (integrable_const _),integral_const_mul,integral_const,
    integral_indicator hm,setIntegral_const,smul_eq_mul]
  have hone : μ.real Set.univ=1 := by simp [Measure.real]
  rw [hone,smul_eq_mul,one_mul,mul_comm (μ.real E) (cap^2)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hspec (sq_nonneg cap)) _

/-- The original first-collision trace, after subtracting the signed fully
erased-row contribution, satisfies the clipped second-moment bound
O(d^(1+ε/4)), with strict margin in the required exponent 1+ε/2. -/
theorem calibrated_collision_trace_sub_erased_rows_clipped {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    ∃ C : ℝ,0≤ C ∧ ∀ᶠ d : ℕ in atTop,let f := retainedWith ε b (witness hε hu).size d
      (∫v,min (((semicircleCollision f 1 v).trace-firstErasedRowTrace ε f v)^2) ((d:ℝ)^2)
        ∂gaussianSample d (m d))≤ C*(d:ℝ)^(1+ε/4) := by
  obtain ⟨C,hC,H⟩ := calibrated_paid_trace_sub_erased_rows hε hu hs fam
  refine ⟨4*C+3,by linarith,?_⟩
  filter_upwards [H,calibrated_collision_core_error hε hu hs fam,witness_pair_columns hε hu,eventually_ge_atTop 2] with d hp hc hsize hd f
  let S := (witness hε hu).size d
  let μ := gaussianSample d (m d)
  let D := (d:ℝ)
  have hd₁ : 1≤ D := by change (1:ℝ)≤(d:ℝ);exact_mod_cast (show 1≤ d by omega)
  have hd₀ : 0< D := lt_of_lt_of_le zero_lt_one hd₁
  let R := D^(-(1/2:ℝ)+ε/8)/32
  let A := fun v : Fin (m d) → Fin d → ℝ => semicircleCollision f 1 v
  let B := remainingPaidContacts (d:=d) (m:=m d) ε f
  let Z := firstErasedRowTrace (d:=d) (m:=m d) ε f
  let X := fun v => (A v).trace-Z v
  let Y := fun v => (B v).trace-Z v
  let V := {v | R<‖A v-B v‖}
  let p := 1/(4*D^2)
  have hb : μ V≤ ENNReal.ofReal p := by
    have h := hc 1 (Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩)
    simpa only [collisionCore,ite_true] using h
  have hr : 0≤ D*R := by dsimp only [R];positivity
  have hy : IsPolyFn Y := by
    have hpB : IsPolyFn (fun v => (B v).trace) := by
      simp only [B,remainingPaidContacts_trace]
      exact (IsPolyFn.sum Finset.univ (fun i _ => pairSector_poly f (terminalAmplitude (d:=d) ε f) _ i i)).add
        (IsPolyFn.sum Finset.univ (fun i _ => pairSector_poly f (terminalAmplitude (d:=d) ε f) _ i i))
    have hz : IsPolyFn Z := IsPolyFn.sum _ fun i _ => diagonalContractionSector_poly f _ _ _ i
    simpa only [Y,sub_eq_add_neg,neg_one_mul] using hpB.add (hz.smul (-1))
  have good (v) (hv : v∉V) : |X v-Y v|≤ D*R := by
    have he : X v-Y v=(A v-B v).trace := by rw [Matrix.trace_sub];dsimp only [X,Y];ring
    rw [he]
    have hm : ‖A v-B v‖≤ R := le_of_not_gt hv
    change |∑i,(A v-B v) i i|≤_
    apply (Finset.abs_sum_le_sum_abs ..).trans
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (VerticalInverse.abs_entry_le_l2_opNorm (A v-B v) i i).trans hm)).trans_eq (by simp [D])
  have total := clipped_square_with_exception (μ:=μ) X Y V (cap:=D) hr (by dsimp only [p];positivity) (hy.pow 2).integrable hb good
  have hS : (S:ℝ)≤ D := by
    have hD := (Real.rpow_le_rpow_of_exponent_le hd₁ (by norm_num : (1/2:ℝ)≤1)).trans_eq (Real.rpow_one D)
    change (4*(S:ℝ)+1)^2≤ D^(1/2:ℝ) at hsize
    nlinarith only [hsize,hD,sq_nonneg (S:ℝ),(Nat.cast_nonneg S : (0:ℝ)≤ S)]
  have Dcap : D≤ D^(1+ε/4) := (Real.rpow_one D).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hd₁ (by linarith))
  have rpow : (D*R)^2≤ D^(1+ε/4) := by
    have he : D*R=D^(1/2+ε/8)/32 := by
      dsimp only [R];rw [←mul_div_assoc,show D*D^(-(1/2:ℝ)+ε/8)=D^(1/2+ε/8) by
        calc _=D^((1:ℝ)+(-(1/2:ℝ)+ε/8)) := by rw [Real.rpow_add hd₀ (1:ℝ) (-(1/2:ℝ)+ε/8),Real.rpow_one]
             _=_ := by congr 1;ring]
    rw [he,div_pow,←Real.rpow_mul_natCast hd₀.le,show (1/2+ε/8)*(2:ℕ)=1+ε/4 by push_cast;ring]
    exact div_le_self (Real.rpow_nonneg hd₀.le _) (by norm_num)
  have tail : D^2*p=1/4 := by dsimp only [p];field_simp
  change (∫v,(Y v)^2 ∂μ)≤ C*(D+(S:ℝ)) at hp
  apply total.trans
  rw [tail]
  nlinarith only [hp,rpow,mul_le_mul_of_nonneg_left hS hC,mul_le_mul_of_nonneg_left Dcap hC,hd₁,Dcap]


/-- The dual linear score with its signed fully erased-row term removed
satisfies the clipped moment statement with the original coefficient one. -/
theorem dual_linear_sub_erased_clipped {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4) :
    CriticalGram.ClippedSecondMoment (ε/2) (fun d v => let P := witness hε hu
      dualGramScore hε hu .linear d v-firstErasedRowTrace ε (retainedWith ε P.dualCoefficients P.size d) v) := by
  let P := witness hε hu
  have hf : IsCalibratedHorizontalFamily hε hu P.samplePlus P.dualCoefficients := Or.inr ⟨rfl,rfl⟩
  obtain ⟨C,_,H⟩ := calibrated_collision_trace_sub_erased_rows_clipped hε hu hs hf
  have big := ((tendsto_rpow_atTop (by positivity : 0<ε/4)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C
  filter_upwards [H,big,eventually_ge_atTop 1] with d hd hc hd₀
  have pos : (0:ℝ)< d := by exact_mod_cast hd₀
  apply hd.trans
  calc
    _ ≤ (d:ℝ)^(ε/4)*(d:ℝ)^(1+ε/4) := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg pos.le _)
    _ = _ := by rw [←Real.rpow_add pos];congr 1;ring


end FirstFluctuation
open FirstFluctuation

/-- A sufficient first-location estimate on the off-diagonal disjoint-cell
field plus the occupied-cell field with at least two Wick pairs. -/
def FirstReducedContactTask (ε : ℝ) (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b S d
    ‖firstReducedContacts ε f v‖≤(d:ℝ)^(-(1/2:ℝ)+ε/8)/16)

theorem criticalWindow_of_reduced_contact_tasks
    (first : OnCalibratedFamilies FirstReducedContactTask)
    (later : OnCalibratedFamilies LaterFrequencyContactTask)
    (escape : OnCalibratedFamilies HorizontalTasks.EscapeLevelTail)
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ, 0<ε → CriticalWindow ε := by
  apply criticalWindow_of_common_and_vertical_tasks _ base pairing
  intro τ hτ hu hs m b fam
  apply HorizontalTasks.common_good_of_first_and_later hτ hu _
    (HorizontalTasks.calibrated_later_collision_of_frequency_tail hτ hu hs fam (later hτ hu hs fam))
    (escape hτ hu hs fam)
  apply ((calibrated_first_reduced_contacts hτ hu hs fam).and (first hτ hu hs fam)).mono
  filter_upwards with d v h
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h.1 h.2).trans_eq (by ring))


/-- The signed first-location field after removing the distinct-row terms with
exactly two Wick pairs at full retained tree cost. -/
noncomputable def FirstFluctuation.firstContactsAfterTwoRows {d m : ℕ} (ε : ℝ) (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) : Mat d :=
  firstReducedContacts ε f v - firstTwoRowContractions ε f v

theorem FirstFluctuation.calibrated_first_contacts_after_two_rows {ε : ℝ} (hε : 0<ε) (hu : ε<1/2) (hs : ε≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hε hu m b) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b (witness hε hu).size d
      ‖semicircleCollision f 1 v-firstContactsAfterTwoRows ε f v‖ ≤ (d:ℝ)^(-(1/2:ℝ)+ε/8)/16) := by
  have h₁ := HorizontalTasks.calibrated_first_collision_core_good hε hu hs fam
  have h₂ := calibrated_paid_reduced_contacts hε hu hs fam (by positivity : 0<ε/8) (by norm_num : (0:ℝ)<64)
  have h₃ := calibrated_first_two_row_good hε hu hs fam (by positivity : 0≤ε/8) (by norm_num : (0:ℝ)<64)
  apply ((h₁.and h₂).and h₃).mono
  filter_upwards with d v h
  let f := retainedWith ε b (witness hε hu).size d
  have he : semicircleCollision f 1 v-firstContactsAfterTwoRows ε f v =
      (semicircleCollision f 1 v-remainingPaidContacts ε f v)+
      (remainingPaidContacts ε f v-firstReducedContacts ε f v)+firstTwoRowContractions ε f v := by
    dsimp only [firstContactsAfterTwoRows]
    abel
  change ‖semicircleCollision f 1 v-firstContactsAfterTwoRows ε f v‖≤_
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h.1.1 h.1.2)) h.2).trans_eq (by ring))

def FirstContactAfterTwoRowsTask (ε : ℝ) (m : ℕ → ℕ) (b : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) => let f := retainedWith ε b S d
    ‖firstContactsAfterTwoRows ε f v‖≤(d:ℝ)^(-(1/2:ℝ)+ε/8)/16)

/-- The first-location hypothesis omits the two Wick contractions on distinct rows. -/
theorem criticalWindow_of_contacts_after_two_rows
    (first : OnCalibratedFamilies FirstContactAfterTwoRowsTask)
    (later : OnCalibratedFamilies LaterFrequencyContactTask)
    (escape : OnCalibratedFamilies HorizontalTasks.EscapeLevelTail)
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ, 0<ε → CriticalWindow ε := by
  apply criticalWindow_of_common_and_vertical_tasks _ base pairing
  intro τ hτ hu hs m b fam
  apply HorizontalTasks.common_good_of_first_and_later hτ hu _
    (HorizontalTasks.calibrated_later_collision_of_frequency_tail hτ hu hs fam (later hτ hu hs fam))
    (escape hτ hu hs fam)
  apply ((calibrated_first_contacts_after_two_rows hτ hu hs fam).and (first hτ hu hs fam)).mono
  filter_upwards with d v h
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h.1 h.2).trans_eq (by ring))


/-- The first-location bound needs vanishing failure probability. Only the later
activation locations enter the union bound. -/
theorem simultaneousLowGood_of_first_and_later_contacts {τ : ℝ} (hτ : 0<τ) (hu : τ<1/2) (hs : τ≤1/4)
    {m : ℕ → ℕ} {b : ℕ → ℕ → ℝ} (fam : IsCalibratedHorizontalFamily hτ hu m b)
    (first : FirstContactAfterTwoRowsTask τ m b (witness hτ hu).size)
    (later : LaterFrequencyContactTask τ m b (witness hτ hu).size) :
    HorizontalTasks.SimultaneousLowGood τ m b (witness hτ hu).size := by
  let I := fun d => Finset.Icc 2 (2*(12*degree τ d+2))
  have hI (d) : I d ⊆ HorizontalTasks.testedLevels τ d := by
    intro s hs
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hs
    exact Finset.mem_Icc.mpr ⟨by omega,h₂.trans (le_max_right ..)⟩
  have hl := HorizontalTasks.calibrated_later_collision_of_frequency_tail hτ hu hs fam later
  have H := HorizontalTasks.common_good_on (m:=m) (c:=b) (S:=(witness hτ hu).size) hτ hu I hI (by
    filter_upwards [hl,HorizontalTasks.low_radius_le_escape hτ hu] with d h hcap s hs
    simpa only [HorizontalTasks.levelRadius,ite_eq_left (Finset.mem_Icc.mp hs).2,min_eq_right hcap] using h s hs)
  have F := (calibrated_first_contacts_after_two_rows hτ hu hs fam).and first
  apply (F.and H).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v hv s hs
  have cap : (d:ℝ)^(-(1/2:ℝ)+τ/8)/8 ≤ (d:ℝ)^(-(1/2:ℝ)+τ/4) :=
    (div_le_self (by positivity) (by norm_num : (1:ℝ)≤8)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (by linarith))
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hs
  by_cases he : s=1
  · subst s
    exact (norm_le_norm_sub_add _ _).trans (((add_le_add hv.1.1 hv.1.2).trans_eq (by ring)).trans cap)
  · have h := hv.2 s (Finset.mem_Icc.mpr ⟨by omega,h₂⟩)
    exact h.trans ((show HorizontalTasks.levelRadius τ d s ≤ _ by simp [HorizontalTasks.levelRadius,h₂]).trans cap)

/-- The all-positive-epsilon window follows from the remaining first contacts,
the later low locations, the unpaid escape terms at deficits two and three,
and the two vertical estimates. -/
theorem criticalWindow_of_contacts_and_two_unpaid_deficits {α : ℝ} (hα : 0≤α) (hpow : 57*α<1)
    (first : OnCalibratedFamilies FirstContactAfterTwoRowsTask)
    (later : OnCalibratedFamilies LaterFrequencyContactTask)
    (escape : OnCalibratedFamilies (TwoUnpaidAnchoredDeficits (fun d : ℕ => ⌊(d:ℝ)^α⌋₊)))
    (base : OnCalibratedFamilies VerticalPolynomial.TransverseBaseTask)
    (pairing : OnCalibratedFamilies VerticalPolynomial.ReferencePairingTask) :
    ∀ ε : ℝ, 0<ε → CriticalWindow ε := by
  apply criticalWindow_of_two_unpaid_anchored_deficits hα hpow _ escape base pairing
  intro τ hτ hu hs m b fam
  exact simultaneousLowGood_of_first_and_later_contacts hτ hu hs fam (first hτ hu hs fam) (later hτ hu hs fam)

end EllipsoidFitting.Roadmap

end

/-! ## `first_collision_attempt` -/

section

/-! # Row-deletion estimates for the first collision trace

The ordinary second-moment proof from the rooted label counts is in
`roadmap.critical_interface_ordinary`. The public untruncated and clipped
statements are in `roadmap.near_optimal_window`. -/

open Filter Topology Asymptotics MeasureTheory
open scoped Matrix.Norms.L2Operator Matrix BigOperators Classical ENNReal
namespace EllipsoidFitting.Roadmap

open Quantitative EllipsoidFitting.Graph ProperRecursion OriginalEstimatesProof

/-- The linear score is the centered Frobenius energy `‖W‖_F² − d`.
Paper: first row of the Gram defect, `CriticalGram.first_row` at zero. -/
theorem linear_score_eq {d m : ℕ} (f : DerivationTree →₀ ℝ) (v : Fin m → Fin d → ℝ) :
    CriticalGram.score f v 0 .linear = frobInner (evaluate v f) (evaluate v f) - d := by
  have h := CriticalGram.first_row f v 0
  simp only [CriticalGram.score, CriticalGram.defect, horizontalRecurrenceLevel_one] at h ⊢
  rw [← h]; simp

end EllipsoidFitting.Roadmap

end

/-! ## `poincare_reductions` -/

section

/-! # Poincaré reductions of the upper empirical-energy variances

The Gaussian Poincaré inequality (`gaussianSample_poincare`) turns a centered second moment of a
polynomial statistic of the sample into the expected squared gradient. Here this is applied to the
nonlinear Gram score: `nonlinear_gram_fluctuation` follows from the single gradient estimate
`E ∑ᵢₐ (∂X/∂vᵢₐ)² ≤ d^(2+ε/2)/5`. -/

open Filter Topology MeasureTheory
open scoped ENNReal

namespace EllipsoidFitting.Roadmap

open EllipsoidFitting

section poly

variable {d m : ℕ}

/-- A polynomial in the sample coordinates is `C¹`. -/
theorem isPolyFn_contDiff {f : (Fin m → Fin d → ℝ) → ℝ} (hf : IsPolyFn f) : ContDiff ℝ 1 f := by
  obtain ⟨P, hP⟩ := hf
  have hfun : f = fun v => MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2) P := funext hP
  rw [hfun]
  clear hfun hP f
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ 1 fun _ : Fin m → Fin d → ℝ => a)
  | add p q hp hq =>
    simp only [map_add]
    exact ContDiff.add hp hq
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact ContDiff.mul hp ((contDiff_apply (𝕜 := ℝ) (F' := fun _ => ℝ) n.2).comp
      (contDiff_apply (𝕜 := ℝ) (F' := fun _ => Fin d → ℝ) n.1))

/-- **Variance of a polynomial statistic by its gradient.** -/
theorem poly_variance_le_gradient {F : (Fin m → Fin d → ℝ) → ℝ} (hF : IsPolyFn F)
    (hg : Integrable (sampleGradSq F) (gaussianSample d m)) :
    ∫ v, (F v - ∫ w, F w ∂gaussianSample d m) ^ 2 ∂gaussianSample d m ≤
      (Real.pi ^ 2 / (8 * d)) * ∫ v, sampleGradSq F v ∂gaussianSample d m :=
  gaussianSample_poincare (isPolyFn_contDiff hF) (hF.pow 2).integrable hg

end poly

/-- **The Poincaré reduction of `nonlinear_gram_fluctuation`.** The centered second moment of the
nonlinear Gram score is bounded by the expected squared gradient of the score in the sample
coordinates. It suffices that `E ∑ᵢₐ (∂X/∂vᵢₐ)² ≤ d^(2+ε/2)/5`.

Paper: not in the paper (roadmap reduction). -/
theorem nonlinear_gram_fluctuation_of_gradient {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hgrad : ∀ᶠ d : ℕ in atTop,
      Integrable (sampleGradSq (dualGramScore hε hu .nonlinear d))
        (gaussianSample d ((witness hε hu).samplePlus d)) ∧
      ∫ v, sampleGradSq (dualGramScore hε hu .nonlinear d) v
          ∂gaussianSample d ((witness hε hu).samplePlus d) ≤ (d : ℝ) ^ (2 + ε / 2) / 5) :
    NonlinearGramFluctuation hε hu := by
  filter_upwards [hgrad, eventually_ge_atTop (1 : ℕ)] with d hg hd
  obtain ⟨hi, hG⟩ := hg
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans_le hd1
  set μ := gaussianSample d ((witness hε hu).samplePlus d) with hμ
  set X := dualGramScore hε hu .nonlinear d with hXdef
  have hX : IsPolyFn X := by
    rw [hXdef]; unfold dualGramScore; exact CriticalGram.score_poly _ _ _
  set mean := ∫ w, X w ∂μ with hmean
  have hsq : Integrable (fun v => (X v - mean) ^ 2) μ := by
    have hY : IsPolyFn (fun v => X v + (-mean)) := hX.add (IsPolyFn.const _)
    simpa [sub_eq_add_neg] using (hY.pow 2).integrable
  have hvar := poly_variance_le_gradient hX hi
  show (∫ v, min ((X v - mean) ^ 2) ((d : ℝ) ^ 2) ∂μ) ≤ (d : ℝ) ^ (1 + ε / 2) / 4
  have h1 : (∫ v, min ((X v - mean) ^ 2) ((d : ℝ) ^ 2) ∂μ) ≤ ∫ v, (X v - mean) ^ 2 ∂μ :=
    integral_mono_of_nonneg (.of_forall fun v => le_min (sq_nonneg _) (sq_nonneg _)) hsq
      (.of_forall fun v => min_le_left _ _)
  refine h1.trans (hvar.trans ?_)
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hp : (d : ℝ) ^ (2 + ε / 2) = (d : ℝ) * (d : ℝ) ^ (1 + ε / 2) := by
    rw [show 2 + ε / 2 = 1 + (1 + ε / 2) by ring, Real.rpow_add hd0, Real.rpow_one]
  have hq : 0 < (d : ℝ) ^ (1 + ε / 2) := Real.rpow_pos_of_pos hd0 _
  calc Real.pi ^ 2 / (8 * d) * ∫ v, sampleGradSq X v ∂μ
      ≤ Real.pi ^ 2 / (8 * d) * ((d : ℝ) ^ (2 + ε / 2) / 5) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
    _ = Real.pi ^ 2 * (d : ℝ) ^ (1 + ε / 2) / 40 := by
        rw [hp]; field_simp; ring
    _ ≤ (d : ℝ) ^ (1 + ε / 2) / 4 := by nlinarith [hpi, hq]

end EllipsoidFitting.Roadmap

end
