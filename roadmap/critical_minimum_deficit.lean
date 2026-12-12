import roadmap.critical_horizontal_short_first
import graph.critical.exceptional_forest_actual
import graph.critical.repeated_circle_completion

/-!
# Critical minimum deficit

This module collects the following parts, each in its own section:

- `critical_horizontal_short_energy`: Squared Frobenius energy of the short random collision sectors
- `critical_paid_cost`: Summing the large-deficit part at arbitrary trace moment order
- `critical_first_deficits`: Two signed sums at the first random collision
- `critical_minimum_deficit`: Minimum-deficit diagrams in the alternating collision moment
-/

/-! ## `critical_horizontal_short_energy` -/

section

/-! # Squared Frobenius energy of the short random collision sectors

The second Schatten moment has no power of the dimension for a short word.
Its finite counting factor stays smaller than any fixed positive dimension
power, uniformly in every positive location of the recurrence.
-/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof HorizontalJoin
open private small_word_budget from roadmap.critical_horizontal_short_first

/-- Cost cutoff at a given location. It coincides with the first-pair cutoff
at location one. -/
noncomputable def levelCutoff (s d : ℕ) : ℕ := ⌊Real.sqrt (Real.log d)/(s+1:ℕ)⌋₊

@[simp] theorem levelCutoff_one (d : ℕ) : levelCutoff 1 d = firstCutoff d := by
  norm_num [levelCutoff,firstCutoff]

private theorem short_count_subpower {η C : ℝ} (hη : 0<η) (hC : 0< C) :
    ∀ᶠ d : ℕ in atTop, ∀ M : ℕ, (M:ℝ) ≤ C*Real.sqrt (Real.log d) →
      (240+4*(M:ℝ))^(9*M) ≤ (d:ℝ)^η := by
  obtain ⟨k,hk⟩ := exists_nat_gt η⁻¹
  have hk0 : 0< k := Nat.cast_pos.mp ((inv_pos.mpr hη).trans hk)
  have hηk : 1≤η*(k:ℝ) := (by
    rw [←one_div] at hk
    linarith only [(div_lt_iff₀ hη).mp hk] : 1<η*(k:ℝ)).le
  filter_upwards [small_word_budget ((k:ℝ)*C) (by positivity),eventually_ge_atTop (1:ℕ)] with d h hd M hM
  have hd1 : (1:ℝ)≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hbig : ((k*M:ℕ):ℝ) ≤ (k:ℝ)*C*Real.sqrt (Real.log d) := by
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
  have hle : (240+4*(M:ℝ))^(9*M*k) ≤ (d:ℝ) := by
    have hKM : M ≤ k*M := Nat.le_mul_of_pos_left M hk0
    apply le_trans _ (h (k*M) hbig)
    rw [show 9*(k*M)=9*M*k by ring]
    apply pow_le_pow_left₀ (by positivity)
    gcongr
  apply (pow_le_pow_iff_left₀ (by positivity : 0≤(240+4*(M:ℝ))^(9*M))
    (Real.rpow_nonneg hd0.le η) hk0.ne').mp
  rw [←pow_mul,←Real.rpow_mul_natCast hd0.le]
  exact hle.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hd1 hηk)

/-- The squared Frobenius norm of the actual short random collision has
expectation at most `d^η`. The uniform quantifiers allow the level, signed
coefficients, sample count, and cutoff to vary with dimension. -/
theorem short_frobenius_energy {η : ℝ} (hη : 0<η) :
    ∀ᶠ d : ℕ in atTop, ∀ (m n S : ℕ) (f : DerivationTree →₀ ℝ),
      (m:ℝ)/(d:ℝ)^2 ≤ 1 → (∀ t ∈ f.support, |f t| ≤ 5^t.cost) →
      (∀ t ∈ f.support, t.cost ≤ S) → ((n+2:ℕ):ℝ)*S ≤ Real.sqrt (Real.log d) →
      (∫ v : Fin m → Fin d → ℝ, let A := randomCollisionPart f (n+1) v
        frobInner A A ∂gaussianSample d m) ≤ (d:ℝ)^η := by
  have ht := (tendsto_rpow_atTop (show 0<η/2 by positivity)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [short_count_subpower (η:=η/2) (C:=2) (by positivity) (by norm_num),
    ht.eventually_ge_atTop 4,eventually_ge_atTop (1:ℕ)] with d hB h4 hd m n S f hm hc hS hs
  let M := 2*1*(n+2)*S
  have hM : ∀ w : Fin (2*1*(n+2)) → f.support, ∑ i, (w i).val.cost ≤ M := by
    intro w
    exact (Finset.sum_le_sum (fun i _ => hS _ (w i).property)).trans_eq (by simp [M])
  have hMd : (M:ℝ) ≤ 2*Real.sqrt (Real.log d) := by
    dsimp only [M]; push_cast at *; linarith only [hs]
  have h := trace_moment (by omega : 0< d) hm (by decide : 0<1) f hc hM
  have he (A : Mat d) : (A*A.transpose).trace = frobInner A A := Matrix.trace_mul_comm _ _
  have hd0 : 0<(d:ℝ) := by exact_mod_cast hd
  have hE : (∫ v : Fin m → Fin d → ℝ, let A := randomCollisionPart f (n+1) v
        frobInner A A ∂gaussianSample d m) ≤ 4*(240+4*(M:ℝ))^(9*M) := by
    simpa only [pow_one,he,Nat.cast_one,sub_self,Real.rpow_zero,mul_one,show (2*1:ℕ)=2 by decide,
      show (2:ℝ)^2=4 by norm_num] using h
  change 4 ≤ (d:ℝ)^(η/2) at h4
  apply hE.trans
  exact (mul_le_mul h4 (hB M hMd) (by positivity) (by positivity)).trans_eq
    (by rw [←Real.rpow_add hd0,add_halves])

/-- On every retained family with bounded activation coefficients, the actual
short part at every positive location satisfies the subpower energy bound
on the full Gaussian sample. -/
theorem retained_short_energy {η : ℝ} (hη : 0<η) :
    ∀ᶠ d : ℕ in atTop, ∀ (m s : ℕ) (b : ℕ → ℝ) (L D S : ℕ), 0< s →
      (m:ℝ)/(d:ℝ)^2 ≤ 1 → (∀ l, |b l|≤5) →
      (∫ v : Fin m → Fin d → ℝ, let A := randomCollisionPart (shortInput (levelCutoff s d) (retained b L D S)) s v
        frobInner A A ∂gaussianSample d m) ≤ (d:ℝ)^η := by
  filter_upwards [short_frobenius_energy hη] with d h m s b L D S hs hm hb
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  apply h m n (levelCutoff (n+1) d) _ hm
  · intro t ht
    simp only [shortInput,Finsupp.support_filter,Finset.mem_filter] at ht
    simpa only [shortInput,Finsupp.filter_apply,ht.2,ite_true] using
      retained_coefficient_abs_le b L D S hb t ht.1
  · intro t ht
    simp only [shortInput,Finsupp.support_filter,Finset.mem_filter] at ht
    exact ht.2
  · have hpos : 0<((n+2:ℕ):ℝ) := by positivity
    have hf := Nat.floor_le (div_nonneg (Real.sqrt_nonneg (Real.log d)) hpos.le)
    exact (mul_comm _ _).le.trans ((le_div_iff₀ hpos).mp hf)

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_paid_cost` -/

section

/-! # Summing the large-deficit part at arbitrary trace moment order

The factor 2^R reserves a summable budget at tree cost R. The remaining
counting task is stated at one fixed cost in `PaidCostFiberBound`. -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof CorePhysical

noncomputable def wordCost {k : ℕ} {f : DerivationTree →₀ ℝ}
    (X : SupportedOriginalWickInput f k) : ℕ := ∑ i, (X.trees i).cost

/-- A diagram's excess dimension deficit pays the absolute count and the
geometric budget for its cost. -/
def PaidAtOrder {k : ℕ} {f : DerivationTree →₀ ℝ} (d q : ℕ)
    (X : SupportedOriginalWickInput f k) : Prop :=
  let R := wordCost X
  let z := dimensionDeficit X.trees X.pattern
  (q:ℤ) ≤ z ∧ (2:ℝ)^R * (240+4*(R:ℝ))^(9*R) ≤ (d:ℝ)^((z:ℝ)-(q:ℝ))

/-- The per-diagram label inequality at moment order 2q. -/
theorem label_factor_at_order {k d m q : ℕ} (hd : 0 < d) (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1)
    (ts : Fin k → DerivationTree) (p : TraceOverlapPattern (Shapes ts)) (w : OverlapWickWitness p)
    {C : ℝ} (hC : C ≤ (d:ℝ)^((dimensionDeficit ts p:ℝ)-(q:ℝ))) :
    C * actualWickLabelFactor ts d m p ≤ (d:ℝ)^(1-(q:ℝ)) := by
  let z := dimensionDeficit ts p
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hl := actualWickLabelFactor_le_actual_aspect (m:=m) ts hd p w
  have ha := pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hm (n:=Nat.card (Quotient p.square))
  have hlabel : actualWickLabelFactor ts d m p ≤ (d:ℝ)*(d:ℝ)^(-(z:ℝ)) :=
    hl.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd'.le ha) (Real.rpow_nonneg hd'.le _))
  calc _ ≤ (d:ℝ)^((z:ℝ)-(q:ℝ))*((d:ℝ)*(d:ℝ)^(-(z:ℝ))) :=
            mul_le_mul hC hlabel (actualWickLabelFactor_nonneg ..) (Real.rpow_nonneg hd'.le _)
       _ = _ := by rw [←mul_assoc,←Real.rpow_add_one hd'.ne',←Real.rpow_add hd']; congr 1; ring

/-- Absolute paid mass in the specified word-cost fiber. -/
noncomputable def paidCostFiber (f : DerivationTree →₀ ℝ) (d m k q R : ℕ) : ℝ :=
  ∑ X : SupportedOriginalWickInput f k, if wordCost X = R ∧ PaidAtOrder d q X
    then supportedOriginalWickWeight d m X else 0

/-- Open proof task. Group the words of cost R as in `paidCollisionDeficitMass_le`
and apply `label_factor_at_order` to each paid diagram. -/
def PaidCostFiberBound : Prop :=
  ∀ (f : DerivationTree →₀ ℝ) (d m k q R : ℕ), 0 < d → (m:ℝ)/(d:ℝ)^2 ≤ 1 →
    (∀ t ∈ f.support, |f t| ≤ 5^t.cost) →
    paidCostFiber f d m k q R ≤ (1/2:ℝ)^R*(d:ℝ)^(1-(q:ℝ))

/-- The fixed-cost estimate suffices for the entire paid mass, uniformly in the
largest permitted word cost and in the moment order. -/
theorem paid_mass_of_cost_fibers (fiber : PaidCostFiberBound) (f : DerivationTree →₀ ℝ)
    {d m k q M : ℕ} (hd : 0 < d) (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1)
    (hcost : ∀ w : Fin k → f.support, ∑ i, (w i).val.cost ≤ M)
    (hc : ∀ t ∈ f.support, |f t| ≤ 5^t.cost) :
    (∑ X : SupportedOriginalWickInput f k, if PaidAtOrder d q X
      then supportedOriginalWickWeight d m X else 0) ≤ 2*(d:ℝ)^(1-(q:ℝ)) := by
  classical
  let Z := fun X : SupportedOriginalWickInput f k =>
    if PaidAtOrder d q X then supportedOriginalWickWeight d m X else 0
  have he : ∑ X, Z X = ∑ R ∈ Finset.range (M+1), paidCostFiber f d m k q R := by
    rw [← Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.range (M+1)) (g:=wordCost)
      (fun X _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hcost X.1))) Z]
    apply Finset.sum_congr rfl
    intro R _
    simp only [Finset.sum_filter,paidCostFiber,Z]
    apply Finset.sum_congr rfl
    intro X _
    by_cases hw : wordCost X = R <;> simp [hw]
  change ∑ X, Z X ≤ _
  rw [he]
  apply (Finset.sum_le_sum (fun R _ => fiber f d m k q R hd hm hc)).trans
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)).sum_le_tsum
    (Finset.range (M+1)) (fun i _ => pow_nonneg (by norm_num) i)
  rwa [tsum_geometric_of_lt_one (by norm_num) (by norm_num),show (1-1/2:ℝ)⁻¹=2 by norm_num] at h

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_first_deficits` -/

section

/-! # Two signed sums at the first random collision

At even trace order 2q, every surviving diagram has dimension deficit at least
q. Once its excess pays the counting cost, its absolute contribution has a
summable bound. The two other contributions retain the signs from the actual
calibrated coefficients and the centering restrictions. -/

open MeasureTheory Matrix Filter Topology
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof CorePhysical
  HorizontalJoin ActualMixedCollision HorizontalChainMoments

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- One term in the actual Gaussian expansion at trace order 2q. -/
noncomputable def signedCollisionTerm {q n : ℕ} (d m : ℕ) {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(n+2))) : ℝ :=
  let flip := alternatingFlip q
  if recoveredPatternSector X.trees C flip X.pattern ∧
    Disjoint (uniformBlockMarks (fun i => if C i then {none} else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) X.witness)
  then (∏ i, f (X.trees i))*actualWickLabelFactor X.trees d m X.pattern else 0

private theorem sector_eq {q n d m : ℕ} (f : DerivationTree →₀ ℝ) (C : Fin (2*q) → Bool) (hq : 0< q) :
    (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i : Fin (2*q) => orientedMatrix
      (randomCollisionLevel f n (C i) v) (alternatingFlip q i))).prod.trace ∂gaussianSample d m) =
    ∑ X : SupportedOriginalWickInput f (2*q*(n+2)), signedCollisionTerm d m C X := by
  rw [integral_trace_randomCollisionLevel_product_eq_original_words, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_trace_recovered_mixed_sectors _ _ _ (by positivity), Fintype.sum_sigma,
    Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only [signedCollisionTerm]
  by_cases hp : recoveredPatternSector (fun i => (w i).val) C (alternatingFlip q) p
  · rw [ite_eq_left hp,partiallyCenteredOverlapWeight_eq_actual_surviving_wicks,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro W _
    simp only [SupportedOriginalWickInput.trees,SupportedOriginalWickInput.pattern,SupportedOriginalWickInput.witness]
    split_ifs <;> simp_all
  · simp [hp, SupportedOriginalWickInput.pattern]

/-- Exact signed expansion of the alternating trace moment. -/
theorem trace_eq_signed_terms {d m q : ℕ} (f : DerivationTree →₀ ℝ) (n : ℕ) (hq : 0< q) :
    (∫ v : Fin m → Fin d → ℝ, let A := randomCollisionPart f (n+1) v
       ((A*A.transpose)^q).trace ∂gaussianSample d m) =
      ∑ C : Fin (2*q) → Bool, ∑ X : SupportedOriginalWickInput f (2*q*(n+2)), signedCollisionTerm d m C X := by
  let flip := alternatingFlip q
  have he (v : Fin m → Fin d → ℝ) :
      ((randomCollisionPart f (n+1) v * (randomCollisionPart f (n+1) v).transpose)^q).trace =
      ∑ C : Fin (2*q) → Bool, (List.ofFn (fun i => orientedMatrix (randomCollisionLevel f n (C i) v) (flip i))).prod.trace := by
    rw [←product_alternatingMatrix]
    have hadd (i : Fin (2*q)) : orientedMatrix (randomCollisionPart f (n+1) v) (flip i) =
        ∑ b : Bool, orientedMatrix (randomCollisionLevel f n b v) (flip i) := by
      rw [← orientedMatrix_sum]
      congr 1
      simp [randomCollisionLevel, randomCollisionPart, add_comm]
    change (List.ofFn (fun i : Fin (2*q) => orientedMatrix (randomCollisionPart f (n+1) v) (flip i))).prod.trace = _
    simp_rw [hadd]
    rw [matrixProduct_sum,Matrix.trace_sum]
  simp_rw [he]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl (fun C _ => sector_eq _ _ hq)
  · intro C _
    apply (matrixProduct_trace_isPolyFn _ (fun i j k => ?_)).integrable
    cases flip i <;> simp only [orientedMatrix,Bool.false_eq_true,ite_false,ite_true,Matrix.transpose_apply] <;>
      apply randomCollisionLevel_isPolyFn

theorem signedCollisionTerm_abs_le {q n d m : ℕ} (f : DerivationTree →₀ ℝ)
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(n+2))) :
    |signedCollisionTerm d m C X| ≤ supportedOriginalWickWeight d m X := by
  dsimp only [signedCollisionTerm,supportedOriginalWickWeight]
  split_ifs
  · rw [abs_mul, Finset.abs_prod, abs_of_nonneg (actualWickLabelFactor_nonneg _ _ _ _)]
  · simp only [abs_zero]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (actualWickLabelFactor_nonneg _ _ _ _)

private theorem deficit_of_nonzero {q n d m : ℕ} (hd : 0< d) (f : DerivationTree →₀ ℝ)
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(n+2)))
    (h : signedCollisionTerm d m C X ≠ 0) : (q:ℤ) ≤ dimensionDeficit X.trees X.pattern := by
  dsimp only [signedCollisionTerm] at h
  split_ifs at h with hs
  · exact survivor_deficit hd f X C (alternatingFlip q) hs.1 hs.2 (right_ne_zero_of_mul h)
  · exact False.elim (h rfl)

/-- The minimum possible dimension deficit among unpaid surviving diagrams. -/
noncomputable def minimumDeficitSum (f : DerivationTree →₀ ℝ) (d m n q : ℕ) : ℝ :=
  ∑ C : Fin (2*q) → Bool, ∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
    if ¬PaidAtOrder d q X ∧ dimensionDeficit X.trees X.pattern = (q:ℤ)
    then signedCollisionTerm d m C X else 0

/-- Positive excess dimension deficit that is still too small to pay the cost
of enumerating all diagram encodings. -/
noncomputable def unpaidExcessSum (f : DerivationTree →₀ ℝ) (d m n q : ℕ) : ℝ :=
  ∑ C : Fin (2*q) → Bool, ∑ X : SupportedOriginalWickInput f (2*q*(n+2)),
    if ¬PaidAtOrder d q X ∧ (q:ℤ) < dimensionDeficit X.trees X.pattern
    then signedCollisionTerm d m C X else 0

/-- Removing the two unpaid sums leaves a term bounded uniformly in the tree
cost cutoff. The paid-fiber task enters only in this last estimate. -/
theorem trace_sub_unpaid_sums_le (fiber : PaidCostFiberBound) {d m n q M : ℕ}
    (hd : 0 < d) (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1) (hq : 0 < q) (f : DerivationTree →₀ ℝ)
    (hc : ∀ t ∈ f.support, |f t| ≤ 5^t.cost)
    (hM : ∀ w : Fin (2*q*(n+2)) → f.support, ∑ i, (w i).val.cost ≤ M) :
    |(∫ v : Fin m → Fin d → ℝ, let A := randomCollisionPart f (n+1) v
      ((A*A.transpose)^q).trace ∂gaussianSample d m) -
        minimumDeficitSum f d m n q - unpaidExcessSum f d m n q| ≤
      (2:ℝ)^(2*q) * (2*(d:ℝ)^(1-(q:ℝ))) := by
  rw [trace_eq_signed_terms f n hq]
  unfold minimumDeficitSum unpaidExcessSum
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hpaid := paid_mass_of_cost_fibers fiber f (k:=2*q*(n+2)) (q:=q) hd hm hM hc
  apply (Finset.sum_le_sum (g:=fun _ => 2*(d:ℝ)^(1-(q:ℝ))) fun C _ => ?_).trans_eq
  · simp
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun X _ => ?_)).trans hpaid
  by_cases hp : PaidAtOrder d q X
  · simp only [hp,not_true_eq_false,false_and,ite_false,ite_true,sub_zero]
    exact signedCollisionTerm_abs_le f C X
  · by_cases hz : signedCollisionTerm d m C X = 0
    · simp [hp,hz]
    · rcases (deficit_of_nonzero hd f C X hz).eq_or_lt with he | he
      · simp [hp,he.symm]
      · simp [hp,ne_of_gt he,he]

/-- One-sided estimates of the two signed sums give the finite operator-tail
bound. The order here is 4q, so a loss of one extra power of d in each
sum can be absorbed by choosing q after the desired exponent. -/
theorem operator_tail_of_unpaid_bounds (fiber : PaidCostFiberBound) {d m n q : ℕ}
    (hd : 0 < d) (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1) (hq : 0 < q)
    (f : DerivationTree →₀ ℝ) (hc : ∀ t ∈ f.support, |f t| ≤ 5^t.cost)
    {U V r : ℝ} (hr : 0 < r)
    (hmin : minimumDeficitSum f d m n (2*q) ≤ U)
    (hexcess : unpaidExcessSum f d m n (2*q) ≤ V) :
    gaussianSample d m {v | r < ‖randomCollisionPart f (n+1) v‖} ≤
      ENNReal.ofReal ((U + V + (2:ℝ)^(2*(2*q))*(2*(d:ℝ)^(1-((2*q:ℕ):ℝ)))) / r^(4*q)) := by
  let A := fun v : Fin m → Fin d → ℝ => randomCollisionPart f (n+1) v
  let T := fun v => ((A v*(A v).transpose)^(2*q)).trace
  let μ := gaussianSample d m
  have hpoly (i j) : IsPolyFn (fun v => A v i j) := by
    have h := (randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=n) f false i j).add
      (randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=n) f true i j)
    simpa only [A,randomCollisionPart,Matrix.add_apply,randomCollisionLevel,Bool.false_eq_true,ite_false,ite_true] using h
  have hi : Integrable T μ := by
    apply (IsPolyFn.trace_pow (fun i j => ?_) (2*q)).integrable
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact IsPolyFn.sum _ fun k _ => (hpoly i k).mul (hpoly j k)
  have hn v : ‖A v‖^(4*q) ≤ T v := norm_four_mul_le_trace_mul_transpose _ hq
  have hM (w : Fin (2*(2*q)*(n+2)) → f.support) :
      ∑ i, (w i).val.cost ≤ (2*(2*q)*(n+2)) * ∑ t ∈ f.support, t.cost := by
    apply (Finset.sum_le_sum fun i _ => Finset.single_le_sum (f:=fun t : DerivationTree => t.cost)
      (fun _ _ => Nat.zero_le _) (w i).property).trans_eq
    simp
  have hx := (abs_le.mp (trace_sub_unpaid_sums_le fiber hd hm (by positivity : 0<2*q) f hc hM)).2
  change (∫ v,T v ∂μ) - _ - _ ≤ _ at hx
  have htail := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun v => (pow_nonneg (norm_nonneg _) _).trans (hn v)) hi (r^(4*q))
  apply (measure_mono (t:={v | r^(4*q) ≤ T v}) (fun v hv =>
    (pow_le_pow_left₀ hr.le (le_of_lt hv) (4*q)).trans (hn v))).trans
  rw [←ofReal_measureReal (measure_ne_top μ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (pow_pos hr _),mul_comm]
  exact htail.trans (by linarith only [hx,hmin,hexcess])

/-- A single moment order suffices for an inverse-square failure probability
at the first location. Each signed sum may lose one power of the dimension
relative to the natural trace scale. -/
theorem first_tail_of_signed_bounds (fiber : PaidCostFiberBound)
    {m : ℕ → ℕ} (f : ℕ → DerivationTree →₀ ℝ) {η : ℝ} {q : ℕ}
    (horder : 5 ≤ 4*(q:ℝ)*η)
    (hm : ∀ᶠ d : ℕ in atTop, (m d:ℝ)/(d:ℝ)^2 ≤ 1)
    (hc : ∀ᶠ d in atTop, ∀ t ∈ (f d).support, |f d t| ≤ 5^t.cost)
    (hmin : ∀ᶠ d in atTop, minimumDeficitSum (f d) d (m d) 0 (2*q) ≤ (d:ℝ)^(2-2*(q:ℝ)))
    (hexcess : ∀ᶠ d in atTop, unpaidExcessSum (f d) d (m d) 0 (2*q) ≤ (d:ℝ)^(2-2*(q:ℝ))) :
    ∀ᶠ d in atTop, gaussianSample d (m d) {v | (d:ℝ)^(-(1/2:ℝ)+η)/16 <
      ‖randomCollisionPart (f d) 1 v‖} ≤ ENNReal.ofReal ((d:ℝ)^(-(2:ℝ))) := by
  have hq : 0 < q := by by_contra! h; have : q=0 := Nat.eq_zero_of_le_zero h; subst q; norm_num at horder
  let C : ℝ := 2+2*(2:ℝ)^(2*(2*q))
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [hm,hc,hmin,hexcess,eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (C*16^(4*q))] with d hm hc h₁ h₂ hd hcst
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have bound := operator_tail_of_unpaid_bounds fiber (by omega : 0< d) hm hq (f d) hc
    (by positivity : 0 < (d:ℝ)^(-(1/2:ℝ)+η)/16) h₁ h₂
  apply bound.trans (ENNReal.ofReal_le_ofReal ?_)
  have hx := Real.rpow_le_rpow_of_exponent_le hd1 (show 1-((2*q:ℕ):ℝ) ≤ 2-2*(q:ℝ) by push_cast; linarith)
  have num := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (2:ℝ)^(2*(2*q))*2)
  apply (div_le_div_of_nonneg_right (b := C*(d:ℝ)^(2-2*(q:ℝ))) (by dsimp [C]; linarith only [num])
    (by positivity)).trans
  rw [div_pow, ←Real.rpow_mul_natCast hd0.le, div_div_eq_mul_div]
  calc _ = (C*16^(4*q))*(d:ℝ)^(2-4*(q:ℝ)*η) := by
             rw [show 2-4*(q:ℝ)*η = (2-2*(q:ℝ))-(-(1/2:ℝ)+η)*((4*q:ℕ):ℝ) by push_cast; ring,
               Real.rpow_sub hd0 (2-2*(q:ℝ)) ((-(1/2:ℝ)+η)*((4*q:ℕ):ℝ))]; ring
       _ ≤ (d:ℝ)*(d:ℝ)^(2-4*(q:ℝ)*η) := mul_le_mul_of_nonneg_right hcst (Real.rpow_nonneg hd0.le _)
       _ = (d:ℝ)^(3-4*(q:ℝ)*η) := by rw [show 3-4*(q:ℝ)*η=1+(2-4*(q:ℝ)*η) by ring,
            Real.rpow_add hd0,Real.rpow_one]
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 (by linarith only [horder])

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_minimum_deficit` -/

section

/-! # Minimum-deficit diagrams in the alternating collision moment

At equality there is one middle block per copy. A middle square is always
the encoded root, even in diagrams mixing the square and circle separator
types. A non-root exceptional row must be an endpoint of its class.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof
  CorePhysical ActualMixedCollision ActualOrientedIntervals MinimalMarkedWick HorizontalChainMoments

private theorem same_setoid {α : Type*} [Finite α] {r s : Setoid α}
    (h : r ≤ s) (hcard : Nat.card (Quotient r) ≤ Nat.card (Quotient s)) : r = s := by
  have hinj := ((quotientProjection_surjective h).bijective_of_nat_card_le hcard).1
  apply le_antisymm h
  intro a b hab
  apply Quotient.exact
  exact hinj (show quotientProjection h (Quotient.mk r a) = quotientProjection h (Quotient.mk r b)
    from Quotient.sound hab)

/-- Each surviving term at the minimum deficit is its own marked quotient. Each copy
has a unique middle block with a one-square or two-circle separator. -/
theorem minimum_survivor_geometry {q n d m : ℕ} (hd : 0 < d)
    {f : DerivationTree →₀ ℝ} (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(n+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0) (hdef : dimensionDeficit X.trees X.pattern = (q : ℤ)) :
    (∃ code : Fin (2*q) → LiteralIntervalMarkCode (n+1) (∑ i, (Shapes X.trees i).vertexCount),
      ∃ hM : (rectangularEndpointMarkFamily (alternatingFlip q) code X.trees).Realized X.pattern,
        MinimalMarkedWick.pattern X.witness _ hM = X.pattern) ∧
    middleStepCount X.pattern = 2*q ∧
    (∀ c : Fin (2*q), ∃! i, referenceRectangularCopy q n i = c ∧ MiddleBlockStep X.pattern i) ∧
    ∀ i, MiddleBlockStep X.pattern i →
      ((middleSquares X.pattern i).card = 1 ∧ (middleCircles X.pattern i).card = 0) ∨
      ((middleSquares X.pattern i).card = 0 ∧ (middleCircles X.pattern i).card = 2) := by
  classical
  dsimp only [signedCollisionTerm] at hterm
  split_ifs at hterm with hsector
  case neg => exact (hterm rfl).elim
  let Dv := ∑ i, (Shapes X.trees i).vertexCount
  have hp := recoveredPatternSector_survivor_property (q := q) (δ := q) (Dv := Dv)
    f hd X C (alternatingFlip q) hsector.1 hsector.2 (right_ne_zero_of_mul hterm) hdef
    (fun i => Finset.single_le_sum (f := fun i => (Shapes X.trees i).vertexCount)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  obtain ⟨code, hM, hgap, _⟩ := hp.marked
  let M := rectangularEndpointMarkFamily (alternatingFlip q) code X.trees
  let p := MinimalMarkedWick.pattern X.witness M hM
  change ∀ c, ∃ i, referenceRectangularCopy q n i = c ∧ MiddleBlockStep p i at hgap
  have hmoment := overlapMoment_ne_zero_of_witness X.trees hd p (MinimalMarkedWick.witness X.witness M hM)
  have hlower := traceOrder_le_dimensionDeficit_of_copy_S_steps X.trees d p hmoment
    (referenceRectangularCopy q n) hgap
  have hcost := dimensionDeficit_sub_pattern X.trees X.witness M hM
  change dimensionDeficit X.trees X.pattern - dimensionDeficit X.trees p =
    (weightedClassLoss p X.pattern : ℤ) at hcost
  have hloss : weightedClassLoss p X.pattern = 0 := by omega
  have hsame : p = X.pattern := by
    unfold weightedClassLoss at hloss
    apply traceOverlapPattern_ext
    · exact same_setoid (squareSetoid_le X.witness M hM) (by omega)
    · exact same_setoid (circleSetoid_le X.witness M hM) (by omega)
  rw [hsame] at hgap
  have hl := card_copies_le_middleStepCount X.pattern (referenceRectangularCopy q n) hgap
  have hu := middleStepCount_le_twice_deficit X.trees d X.pattern hp.nonzero
  rw [Fintype.card_fin] at hl
  have hcount : middleStepCount X.pattern = 2*q := by omega
  refine ⟨⟨code, hM, hsame⟩, hcount, ?_, ?_⟩
  · let owner (i : {s // MiddleBlockStep X.pattern s}) := referenceRectangularCopy q n i.val
    have hsurj : Function.Surjective owner := by
      intro c
      obtain ⟨i, hic, hi⟩ := hgap c
      exact ⟨⟨i, hi⟩, hic⟩
    have hcard : Fintype.card {s // MiddleBlockStep X.pattern s} = Fintype.card (Fin (2*q)) := by
      simpa only [Fintype.card_subtype, Fintype.card_fin, middleStepCount] using hcount
    have hinj := ((Fintype.bijective_iff_surjective_and_card owner).2 ⟨hsurj,hcard⟩).1
    intro c
    obtain ⟨i, hic, hi⟩ := hgap c
    refine ⟨i, ⟨hic, hi⟩, ?_⟩
    rintro j ⟨hjc, hj⟩
    exact congrArg Subtype.val (hinj (a₁ := ⟨j,hj⟩) (a₂ := ⟨i,hi⟩) (hjc.trans hic.symm))
  · exact S_step_middle_cases_of_critical X.trees d X.pattern hp.nonzero (by rw [hcount,hdef]; push_cast; ring)


/-- The blocks in which the middle separator is a square. -/
noncomputable def squareSeparatorBlocks {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Finset (Fin k) :=
  Finset.univ.filter fun i => MiddleBlockStep p i ∧ (middleCircles p i).card = 0

/-- All middle row addresses are determined by the square-separator blocks alone. -/
theorem middle_rows_eq_separator_roots {k d : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p ≠ 0)
    (hsat : (middleStepCount p : ℤ) = 2 * dimensionDeficit ts p) :
    middleOccurrences p.square Sigma.fst = rootRowSupport ts (squareSeparatorBlocks p) := by
  ext b
  rcases b with ⟨i,b⟩
  rw [mem_rootRowSupport_iff]
  simp only [middleOccurrences,squareSeparatorBlocks,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    change squareFirst p ⟨i,b⟩ < i ∧ i < squareLast p ⟨i,b⟩ at h
    have hS : MiddleBlockStep p i :=
      ⟨fun hF => (ne_of_lt h.1) (hF.1 b), fun hR => (ne_of_lt h.2) (hR.1 b).symm⟩
    have hb : b ∈ middleSquares p i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have hc : (middleCircles p i).card = 0 := by
      rcases S_step_middle_cases_of_critical ts d p hp hsat i hS with hc | hc
      · exact hc.2
      · have := Finset.card_pos.mpr ⟨b, hb⟩
        omega
    refine ⟨⟨hS,hc⟩,?_⟩
    rw [S_middleSquares_eq_root_of_critical_no_middle_circles ts d p hp hsat i hS hc] at hb
    exact Finset.mem_singleton.mp hb
  · rintro ⟨⟨hS,hc⟩,rfl⟩
    exact S_root_middle_of_no_middle_circles ts d p hp i hS hc

open private exceptional_endpoint_card_le from graph.scalar.count_budget

/-- An exceptional class can have non-root rows at its two endpoints only.
The count scales with the number of actual square separators. -/
theorem exceptional_nonroots_le {k d : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p ≠ 0)
    (hsat : (middleStepCount p : ℤ) = 2 * dimensionDeficit ts p) :
    ((exceptionalSquareOccurrences p).filter fun b => b.2 ≠ encodedRootRow ts b.1).card ≤
      2 * (squareSeparatorBlocks p).card := by
  let E := exceptionalSquareOccurrences p
  let F := E.filter fun b => b.1 = squareFirst p b
  let L := E.filter fun b => b.1 = squareLast p b
  have hsub : E.filter (fun b => b.2 ≠ encodedRootRow ts b.1) ⊆ F ∪ L := by
    intro b hb
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hb
    by_cases hF : b.1 = squareFirst p b
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,hF⟩)
    apply Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb,?_⟩)
    by_contra hL
    have hm : b ∈ middleOccurrences p.square Sigma.fst := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_ne (firstAppearance_le p.square Sigma.fst b) (Ne.symm hF),
      lt_of_le_of_ne (le_lastAppearance p.square Sigma.fst b) hL⟩
    rw [middle_rows_eq_separator_roots ts p hp hsat] at hm
    exact hne ((mem_rootRowSupport_iff ts _ _).mp hm).2
  have hinj : ∀ a b : SquareOccurrence (Shapes ts), a.1 = b.1 → p.square.r a b → a=b := by
    rintro ⟨i,a⟩ ⟨j,b⟩ hij hab
    change i = j at hij
    subst j
    exact congrArg (Sigma.mk i) (p.square_injective i a b hab)
  have hF : F.card ≤ (exceptionalSquares p).card :=
    exceptional_endpoint_card_le p.square Sigma.fst hinj (firstAppearance p.square Sigma.fst)
  have hL : L.card ≤ (exceptionalSquares p).card :=
    exceptional_endpoint_card_le p.square Sigma.fst hinj (lastAppearance p.square Sigma.fst)
  have hm := exceptionalClasses_card_le_middleOccurrences p.square Sigma.fst
  rw [middle_rows_eq_separator_roots ts p hp hsat,rootRowSupport_card] at hm
  change (exceptionalSquares p).card ≤ _ at hm
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)

/-- An internal middle circle uses a middle block whose separator has no row.
This gives a common budget for the two kinds of free addresses. -/
theorem internal_circles_add_square_separators_le {k d : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p ≠ 0)
    (hsat : (middleStepCount p : ℤ) = 2 * dimensionDeficit ts p) :
    (internalMiddleStepCircleOccurrences p).card + (squareSeparatorBlocks p).card ≤
      middleStepCount p := by
  rw [internalMiddleStepCircleOccurrences_card]
  have ha : (squareSeparatorBlocks p).card = ∑ i,
      if MiddleBlockStep p i ∧ (middleCircles p i).card = 0 then 1 else 0 := by
    exact (Finset.sum_boole (R := ℕ) (fun i => MiddleBlockStep p i ∧ (middleCircles p i).card = 0) Finset.univ).symm
  have hb : middleStepCount p = ∑ i, if MiddleBlockStep p i then 1 else 0 := by
    simp [middleStepCount]
  rw [ha,hb,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hs hsep hmid <;> try omega
  all_goals
    first
    | have hi := Finset.card_le_card (internalMiddleCircles_subset p i)
      have h := hsep.2
      exact Nat.add_le_add_right (by exact hi.trans h.le) _
    | exact (Nat.add_zero _).le.trans (internalMiddleCircles_card_le_one_of_critical ts d p hp hsat i hs)
    | simp_all

/-- In an actual surviving term of trace order 2q, the exceptional non-root
rows and the internal middle circles use at most 4q addresses in total,
with each internal circle charged twice. -/
theorem minimum_survivor_address_bound {q n d m : ℕ} (hd : 0 < d)
    {f : DerivationTree →₀ ℝ} (C : Fin (2*q) → Bool)
    (X : SupportedOriginalWickInput f (2*q*(n+2)))
    (hterm : signedCollisionTerm d m C X ≠ 0)
    (hdef : dimensionDeficit X.trees X.pattern = (q : ℤ)) :
    ((exceptionalSquareOccurrences X.pattern).filter
      fun b => b.2 ≠ encodedRootRow X.trees b.1).card +
        2 * (internalMiddleStepCircleOccurrences X.pattern).card ≤ 4*q := by
  have hs := (minimum_survivor_geometry hd C X hterm hdef).2.1
  have hsat : (middleStepCount X.pattern : ℤ) = 2 * dimensionDeficit X.trees X.pattern := by
    rw [hs,hdef]
    push_cast
    ring
  have hp := overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness
  have hr := exceptional_nonroots_le X.trees X.pattern hp hsat
  have hc := internal_circles_add_square_separators_le X.trees X.pattern hp hsat
  apply (Nat.add_le_add_right hr _).trans
  omega


/-- Cost and the number of root separators determine both free label counts. -/
theorem minimum_class_counts {k d q : ℕ} (ts : Fin k → DerivationTree)
    (p : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p ≠ 0)
    (hcount : middleStepCount p = 2*q) (hdef : dimensionDeficit ts p = (q : ℤ)) :
    Nat.card (Quotient p.square) = ((∑ i, (ts i).cost) - (squareSeparatorBlocks p).card)/2 ∧
    Nat.card (Quotient p.circle) = (∑ i, (ts i).cost) + (squareSeparatorBlocks p).card + 1 - q := by
  have hsat : (middleStepCount p : ℤ) = 2 * dimensionDeficit ts p := by
    rw [hcount,hdef]
    push_cast
    ring
  have hb := aspect_square_cost_balance ts d p hp
  rw [←OriginalEstimatesProof.exceptionalExcess_middle_occurrence_card,middle_rows_eq_separator_roots ts p hp hsat,
    rootRowSupport_card] at hb
  unfold dimensionDeficit at hdef
  omega

/-- The two integers indexing a minimum-deficit coefficient. -/
noncomputable def minimumFiberIndex {k : ℕ} {f : DerivationTree →₀ ℝ}
    (X : SupportedOriginalWickInput f k) : ℕ × ℕ :=
  (∑ i, (X.trees i).cost, (squareSeparatorBlocks X.pattern).card)

/-- All the dependence of a fiber's label weight on sample size and dimension. -/
noncomputable def minimumFiberLabel (d m q : ℕ) (a : ℕ × ℕ) : ℝ :=
  (m.descFactorial ((a.1-a.2)/2) : ℝ) * (d.descFactorial (a.1+a.2+1-q) : ℝ) *
    (d : ℝ)⁻¹ ^ (2*a.1)

private def sectorSurvives {q n : ℕ} {f : DerivationTree →₀ ℝ}
    (C : Fin (2*q) → Bool) (X : SupportedOriginalWickInput f (2*q*(n+2))) : Prop :=
  recoveredPatternSector X.trees C (alternatingFlip q) X.pattern ∧
    Disjoint (uniformBlockMarks (fun i => if C i then {none} else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (alternatingFlip q i))) X.witness)

/-- The signed combinatorial weight, with all finite row and column labeling removed. -/
noncomputable def minimumFiberCoefficient (f : DerivationTree →₀ ℝ) (n q : ℕ) (a : ℕ × ℕ) : ℝ :=
  ∑ C : Fin (2*q) → Bool, ∑ X ∈ Finset.univ.filter (fun X : SupportedOriginalWickInput f (2*q*(n+2)) =>
      minimumFiberIndex X = a),
    if dimensionDeficit X.trees X.pattern = (q : ℤ) ∧ middleStepCount X.pattern = 2*q ∧ sectorSurvives C X
    then ∏ i, f (X.trees i) else 0

open EllipsoidFitting.Roadmap.ShortCollision (wordCost)

private theorem minimum_unpaid {d q n : ℕ} {f : DerivationTree →₀ ℝ} (hq : 0< q)
    (X : SupportedOriginalWickInput f (2*q*(n+2))) (hz : dimensionDeficit X.trees X.pattern = (q : ℤ)) :
    ¬PaidAtOrder d q X := by
  intro h
  have hR : 0 < wordCost X := by
    let i : Fin (2*q*(n+2)) := ⟨0,by positivity⟩
    exact ((X.trees i).cost_pos).trans_le (Finset.single_le_sum (f:=fun i => (X.trees i).cost)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have he := h.2
  change (2:ℝ)^(wordCost X)*(240+4*(wordCost X:ℝ))^(9*wordCost X) ≤
    (d:ℝ)^((dimensionDeficit X.trees X.pattern:ℝ)-(q:ℝ)) at he
  rw [hz,Int.cast_natCast,sub_self,Real.rpow_zero] at he
  have h₁ := one_lt_pow₀ (by norm_num : (1:ℝ)<2) hR.ne'
  have h₂ : (1:ℝ) ≤ (240+4*(wordCost X:ℝ))^(9*wordCost X) :=
    one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) (wordCost X)])
  exact (not_lt_of_ge he) (h₁.trans_le (le_mul_of_one_le_right (by positivity) h₂))

/-- Sum signs within each fiber before applying its common finite-sample factor.
For fixed tree coefficients the fiber coefficients are independent of both d and m. -/
theorem minimumDeficitSum_eq_fibers {d m n q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (f : DerivationTree →₀ ℝ) :
    minimumDeficitSum f d m n q =
      ∑ a ∈ (Finset.univ : Finset (SupportedOriginalWickInput f (2*q*(n+2)))).image minimumFiberIndex,
        minimumFiberLabel d m q a * minimumFiberCoefficient f n q a := by
  classical
  let Ω := SupportedOriginalWickInput f (2*q*(n+2))
  let A := (Finset.univ : Finset Ω).image minimumFiberIndex
  let coeff (C : Fin (2*q) → Bool) (X : Ω) :=
    if dimensionDeficit X.trees X.pattern = (q:ℤ) ∧ middleStepCount X.pattern = 2*q ∧ sectorSurvives C X
    then ∏ i, f (X.trees i) else 0
  let label := minimumFiberLabel d m q
  have each (C : Fin (2*q) → Bool) (X : Ω) :
      (if ¬PaidAtOrder d q X ∧ dimensionDeficit X.trees X.pattern = (q:ℤ)
        then signedCollisionTerm d m C X else 0) = label (minimumFiberIndex X) * coeff C X := by
    by_cases hz : dimensionDeficit X.trees X.pattern = (q:ℤ)
    · rw [ite_eq_left ⟨minimum_unpaid hq X hz,hz⟩]
      by_cases hS : middleStepCount X.pattern = 2*q
      · have hcounts := minimum_class_counts X.trees X.pattern
          (overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness) hS hz
        have hl : actualWickLabelFactor X.trees d m X.pattern = label (minimumFiberIndex X) := by
          unfold actualWickLabelFactor
          rw [hcounts.1,hcounts.2]
          rfl
        dsimp only [signedCollisionTerm]
        rw [hl]
        split_ifs with hcond
        · have hs : sectorSurvives C X := hcond
          simp [coeff,hz,hS,hs,mul_comm]
        · have hs : ¬sectorSurvives C X := hcond
          simp [coeff,hs]
      · have he : signedCollisionTerm d m C X = 0 := by
          by_contra h
          exact hS (minimum_survivor_geometry hd C X h hz).2.1
        simp [he,coeff,hS]
    · simp [hz,coeff]
  unfold minimumDeficitSum
  change _ = ∑ a ∈ A, label a * ∑ C, ∑ X ∈ Finset.univ.filter (fun X : Ω => minimumFiberIndex X = a), coeff C X
  simp_rw [each, Finset.mul_sum]
  rw [Finset.sum_comm (s := A)]
  apply Finset.sum_congr rfl
  intro C _
  calc
    _ = ∑ a ∈ A, ∑ X ∈ Finset.univ.filter (fun X : Ω => minimumFiberIndex X = a),
          label (minimumFiberIndex X) * coeff C X := by
      exact (Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=A) (g:=minimumFiberIndex)
        (fun X h => Finset.mem_image_of_mem _ h) _).symm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun X h => by
      rw [(Finset.mem_filter.mp h).2]

/-- The signed coefficients can be combined before taking their positive parts.
The row aspect supplies the exact power indexed by the two statistics. -/
theorem minimumDeficitSum_le_weighted_fibers {d m n q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (f : DerivationTree →₀ ℝ) :
    minimumDeficitSum f d m n q ≤ (d:ℝ)^(1-(q:ℝ)) *
      ∑ a ∈ (Finset.univ : Finset (SupportedOriginalWickInput f (2*q*(n+2)))).image minimumFiberIndex,
        ((m:ℝ)/(d:ℝ)^2)^((a.1-a.2)/2) * max (minimumFiberCoefficient f n q a) 0 := by
  classical
  let Ω := SupportedOriginalWickInput f (2*q*(n+2))
  let ρ := (m:ℝ)/(d:ℝ)^2
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [minimumDeficitSum_eq_fibers hd hq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases hex : ∃ X : Ω, minimumFiberIndex X = a ∧
      dimensionDeficit X.trees X.pattern = (q:ℤ) ∧ middleStepCount X.pattern = 2*q
  · obtain ⟨X,rfl,hz,hc⟩ := hex
    have hh := minimum_class_counts X.trees X.pattern
      (overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness) hc hz
    have hl : actualWickLabelFactor X.trees d m X.pattern = minimumFiberLabel d m q (minimumFiberIndex X) := by
      unfold actualWickLabelFactor
      rw [hh.1,hh.2]
      rfl
    let a := minimumFiberIndex X
    let B := minimumFiberCoefficient f n q a
    have h := actualWickLabelFactor_le_actual_aspect (m:=m) X.trees hd X.pattern X.witness
    rw [hl,hz,Int.cast_natCast,hh.1] at h
    change minimumFiberLabel d m q a ≤ d*ρ^((a.1-a.2)/2)*(d:ℝ)^(-(q:ℝ)) at h
    change minimumFiberLabel d m q a * B ≤ (d:ℝ)^(1-(q:ℝ))*(ρ^((a.1-a.2)/2)*max B 0)
    calc
      _ ≤ minimumFiberLabel d m q a * max B 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by unfold minimumFiberLabel; positivity)
      _ ≤ (d*ρ^((a.1-a.2)/2)*(d:ℝ)^(-(q:ℝ))) * max B 0 :=
        mul_le_mul_of_nonneg_right h (le_max_right _ _)
      _ = _ := by rw [sub_eq_add_neg,Real.rpow_add hdR,Real.rpow_one]; ring
  · have hz : minimumFiberCoefficient f n q a = 0 := by
      unfold minimumFiberCoefficient
      apply Finset.sum_eq_zero
      intro C _
      apply Finset.sum_eq_zero
      intro X hX
      split_ifs with hh
      · exact (hex ⟨X,(Finset.mem_filter.mp hX).2,hh.1,hh.2.1⟩).elim
      · rfl
    rw [hz]
    simp

/-- At a fixed trace order the open minimum-deficit target follows from a
linear-in-d bound for the combinatorial coefficients, with one aspect
discount per pair of row occurrences. -/
theorem minimumDeficitSum_le_of_fiber_budget {d m n q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (f : DerivationTree →₀ ℝ)
    (hbudget : (∑ a ∈ (Finset.univ : Finset (SupportedOriginalWickInput f (2*q*(n+2)))).image minimumFiberIndex,
        ((m:ℝ)/(d:ℝ)^2)^((a.1-a.2)/2) * max (minimumFiberCoefficient f n q a) 0) ≤ d) :
    minimumDeficitSum f d m n q ≤ (d:ℝ)^(2-(q:ℝ)) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  apply (minimumDeficitSum_le_weighted_fibers hd hq f).trans
  apply (mul_le_mul_of_nonneg_left hbudget (Real.rpow_nonneg hp.le _)).trans_eq
  rw [←Real.rpow_add_one hp.ne',show 1-(q:ℝ)+1=2-(q:ℝ) by ring]

end EllipsoidFitting.Roadmap.ShortCollision

end
