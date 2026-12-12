import roadmap.critical_row_physical
import graph.polynomial.horizontal.fourier_contraction
import proof.vertical.fresh_split
import proof.vertical.long_masked_creation_moment
import roadmap.critical_minimum_deficit
import roadmap.critical_nonback_deficit_mass

/-!
# Critical unpaid operator

This module collects the following parts, each in its own section:

- `critical_row_pin_identity`: Exact row-deletion energy of a graph matrix
- `critical_unpaid_cost`: Localization of the unpaid first-collision diagrams
- `critical_unpaid_operator`: Operator tails for horizontal words up to logarithmic cost
-/

/-! ## `critical_row_pin_identity` -/

section

/-! # Exact row-deletion energy of a graph matrix

Deleting a sample row removes exactly the injective labelings that use it.
For shapes without isolated squares, these labelings are exactly the Hermite
coefficients with positive degree in that row. -/

open scoped Classical BigOperators
open MeasureTheory
namespace EllipsoidFitting.Roadmap.ChainEnergy
open EllipsoidFitting.Graph EllipsoidFitting.Graph.BipartiteShape
  EllipsoidFitting.Graph.RemainingScaffold.FreshQuadraticGate

open private pinFourier from roadmap.critical_row_physical

private theorem integral_pin_pair {d m : ℕ} (r : Fin m) (a b : FourierIndex d m →₀ ℝ) :
    (∫ v, fourierEval v (pinFourier r a) * fourierEval v (pinFourier r b)
      ∂gaussianSample d m) =
      ∑ F ∈ Finset.univ.filter (fun F : FourierIndex d m => ∃ k, F r k ≠ 0),
        a F * b F * fourierWeight F := by
  rw [integral_fourierEval_mul,fourierPairing,Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ (by intro f; simp),Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro F _
  change (a.filter _ F) * ((b.filter _ F) * fourierWeight F) = _
  by_cases h : ∃ k, F r k ≠ 0 <;> simp [h,mul_assoc]

/-- Summing the squared loss over all possible deleted rows weights each full
shape covariance by its actual number of square vertices. The cross version
also applies to signed finite combinations. -/
theorem deleted_shape_cross {d m : ℕ} (r : Fin (m+1)) (τ σ : BipartiteShape)
    (hτ : ∀ a b, τ.index a b ≤ 2) (hσ : ∀ a b, σ.index a b ≤ 2)
    (hrτ : ∀ a, ∃ b, τ.index a b ≠ 0) (hcτ : ∀ b, ∃ a, τ.index a b ≠ 0)
    (hrσ : ∀ a, ∃ b, σ.index a b ≠ 0) (hcσ : ∀ b, ∃ a, σ.index a b ≠ 0) :
    ((m+1 : ℕ) : ℝ) *
        (∫ v, frobInner (τ.matrix v - τ.matrix (deleteRow r v))
          (σ.matrix v - σ.matrix (deleteRow r v)) ∂gaussianSample d (m+1)) =
      (τ.squares : ℝ) *
        (∑ i : Fin d, ∑ j : Fin d, ∫ v, τ.matrix v i j * σ.matrix v i j
          ∂gaussianSample d (m+1)) := by
  let P : Fin 1 ↪ Fin (m+1) := ⟨fun _ => r, fun _ _ _ => Subsingleton.elim ..⟩
  let Q : Fin 0 ↪ Fin d := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  have hpins (F : FourierIndex d (m+1)) :
      HorizontalPins.UsesPins P Q F ↔ ∃ k, F r k ≠ 0 := by
    simp [HorizontalPins.UsesPins,P]
    rfl
  have hcost := HorizontalPins.pinned_matrix_cross P Q τ σ hτ hσ hrτ hcτ hrσ hcσ
  simp only [Nat.descFactorial_one,Nat.descFactorial_zero,mul_one,hpins] at hcost
  refine Eq.trans (congrArg (((m+1 : ℕ) : ℝ) * ·) ?_) hcost
  simp only [frobInner_eq_sum,Matrix.sub_apply,matrix_sub_deleteRow_entry r τ hτ hrτ,
    matrix_sub_deleteRow_entry r σ hσ hrσ]
  let A := fun i j : Fin d => pinFourier r (τ.matrixFourier (d:=d) hτ i j)
  let B := fun i j : Fin d => pinFourier r (σ.matrixFourier (d:=d) hσ i j)
  change (∫ v, ∑ i, ∑ j, fourierEval v (A i j) * fourierEval v (B i j) ∂_) = _
  have hi (i j : Fin d) := ((fourierEval_isPolyFn (A i j)).mul (fourierEval_isPolyFn (B i j))).integrable
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => integral_pin_pair r _ _

end EllipsoidFitting.Roadmap.ChainEnergy

end

/-! ## `critical_unpaid_cost` -/

section

/-! # Localization of the unpaid first-collision diagrams

One unit of excess dimension deficit pays for a replicated word of cost
comparable to log d / log log d. More generally the budget uses the actual
excess, so that larger deficits remove a larger range of costs. At the
slightly relaxed trace scale one additional dimension power is available.
-/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof CorePhysical
  HorizontalJoin ActualMixedCollision HorizontalChainMoments

open EllipsoidFitting.Roadmap.ShortCollision (wordCost)
open private deficit_of_nonzero from roadmap.critical_minimum_deficit

noncomputable local instance unpaidWitnessFintype {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- A sufficient word cost budget when the available logarithmic dimension
factor is `x`. -/
noncomputable def costBudget (x : ℝ) : ℝ := x / (1 + 9 * Real.log (240 + 4*x))

/-- Total cost payable by a single unit of excess deficit. -/
noncomputable def replicatedCostBudget (d : ℕ) : ℝ := costBudget (Real.log d)

private theorem count_at_budget {x : ℝ} {R : ℕ} (hx : 0 ≤ x)
    (hR : (R:ℝ) ≤ costBudget x) :
    (2:ℝ)^R * (240 + 4*(R:ℝ))^(9*R) ≤ Real.exp x := by
  have hL : 0 ≤ Real.log (240+4*x) := Real.log_nonneg (by linarith)
  have hpos : 0 < 1 + 9*Real.log (240+4*x) := by linarith
  have hprod := (le_div_iff₀ hpos).mp hR
  have hRx : (R:ℝ) ≤ x := (le_mul_of_one_le_right (Nat.cast_nonneg R)
    (by linarith only [hL] : 1 ≤ 1 + 9*Real.log (240+4*x))).trans hprod
  have hbase : Real.log (240+4*(R:ℝ)) ≤ Real.log (240+4*x) :=
    Real.log_le_log (by positivity) (by linarith)
  have htwo : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos x)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
  push_cast
  nlinarith only [hprod,mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg R),
    mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg R)]

theorem counting_factor_le_of_cost_le_budget {d R : ℕ} (hd : 0< d)
    (hR : (R:ℝ) ≤ replicatedCostBudget d) :
    (2:ℝ)^R * (240+4*(R:ℝ))^(9*R) ≤ d := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  simpa only [Real.exp_log (zero_lt_one.trans_le hd1)] using
    count_at_budget (Real.log_nonneg hd1) hR

/-- An unpaid diagram above the indicated deficit floor must have cost
exceeding the budget for *all* its excess powers of dimension. -/
theorem unpaid_cost_gt {k q d : ℕ} {f : DerivationTree →₀ ℝ}
    (X : SupportedOriginalWickInput f k) (hd : 0< d)
    (hz : (q:ℤ) ≤ dimensionDeficit X.trees X.pattern) (hu : ¬PaidAtOrder d q X) :
    costBudget (((dimensionDeficit X.trees X.pattern:ℝ)-(q:ℝ))*Real.log d) <
      ((∑ i, (X.trees i).cost : ℕ):ℝ) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hzd : (q:ℝ) ≤ (dimensionDeficit X.trees X.pattern:ℝ) := by exact_mod_cast hz
  by_contra! h
  apply hu
  refine ⟨hz, ?_⟩
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hd1),mul_comm (Real.log _)]
  exact count_at_budget (mul_nonneg (sub_nonneg.mpr hzd) (Real.log_nonneg hd1)) h

/-- At any positive excess the replicated cost exceeds the one-power budget,
which is independent of the diagram and of the maximal permitted tree. -/
theorem replicatedCostBudget_lt_of_unpaid {k q d : ℕ} {f : DerivationTree →₀ ℝ}
    (X : SupportedOriginalWickInput f k) (hd : 0< d)
    (hz : (q:ℤ) < dimensionDeficit X.trees X.pattern) (hu : ¬PaidAtOrder d q X) :
    replicatedCostBudget d < ((∑ i, (X.trees i).cost : ℕ):ℝ) := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hz' : (q:ℤ)+1 ≤ dimensionDeficit X.trees X.pattern := by omega
  have hzr : (q:ℝ)+1 ≤ (dimensionDeficit X.trees X.pattern:ℝ) := by exact_mod_cast hz'
  by_contra! h
  apply hu
  refine ⟨hz.le,(counting_factor_le_of_cost_le_budget hd h).trans ?_⟩
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd1
    (by linarith only [hzr] : 1 ≤ (dimensionDeficit X.trees X.pattern:ℝ)-(q:ℝ))

/-- Remaining signed mass at trace order `2(q+1)` after reserving one power
of dimension to count additional diagrams in absolute value. -/
noncomputable def residualTraceSum (f : DerivationTree →₀ ℝ) (d m n q : ℕ) : ℝ :=
  ∑ C : Fin (2*(q+1)) → Bool, ∑ X : SupportedOriginalWickInput f (2*(q+1)*(n+2)),
    if ¬PaidAtOrder d q X ∧ replicatedCostBudget d < ((∑ i, (X.trees i).cost : ℕ):ℝ)
      then signedCollisionTerm d m C X else 0

/-- The remainder estimate has no hypotheses on diagrams beyond the
coefficient envelope. Every term of the residual has large replicated cost,
even at the minimum possible deficit. -/
theorem trace_sub_residual_le {d m n q : ℕ}
    (hd : 0< d) (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1) (f : DerivationTree →₀ ℝ)
    (hc : ∀ t ∈ f.support, |f t| ≤ 5^t.cost) :
    |(∫ v : Fin m → Fin d → ℝ, let A := randomCollisionPart f (n+1) v
       ((A*A.transpose)^(q+1)).trace ∂gaussianSample d m) - residualTraceSum f d m n q| ≤
      (2:ℝ)^(2*(q+1)) * (2*(d:ℝ)^(1-(q:ℝ))) := by
  let k := 2*(q+1)*(n+2)
  have hM (w : Fin k → f.support) : ∑ i, (w i).val.cost ≤ k * ∑ t ∈ f.support, t.cost := by
    apply (Finset.sum_le_sum fun i _ => Finset.single_le_sum (f:=fun t : DerivationTree => t.cost)
      (fun _ _ => Nat.zero_le _) (w i).property).trans_eq
    simp
  have hpaid := paid_mass_of_cost_fibers paidCostFiberBound f (q:=q) hd hm hM hc
  rw [trace_eq_signed_terms f n (by omega),residualTraceSum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (g:=fun _ => 2*(d:ℝ)^(1-(q:ℝ))) fun C _ => ?_).trans_eq
  · simp
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun X _ => ?_)).trans hpaid
  by_cases hp : PaidAtOrder d q X
  · simp only [hp,not_true_eq_false,false_and,ite_false,ite_true,sub_zero]
    exact signedCollisionTerm_abs_le f C X
  · by_cases ht : signedCollisionTerm d m C X = 0
    · simp [hp,ht]
    · have hz := deficit_of_nonzero hd f C X ht
      have hcost := replicatedCostBudget_lt_of_unpaid X hd (by push_cast at hz; omega) hp
      rw [ite_eq_left ⟨hp,hcost⟩, ite_eq_right hp, sub_self, abs_zero]

end EllipsoidFitting.Roadmap.ShortCollision

end

/-! ## `critical_unpaid_operator` -/

section

/-! # Operator tails for horizontal words up to logarithmic cost

The replicated counting factor fits in one dimension power throughout a
larger range than the square-root logarithmic truncation. Both random
collision sectors are included, with the original signed coefficients. -/

open Filter Topology MeasureTheory Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Roadmap.ShortCollision
open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof HorizontalJoin

/-- Every fixed multiple of the previous replicated cutoff fits eventually
inside the new cost budget. -/
theorem sqrt_log_le_replicatedCostBudget (C : ℝ) (hC : 0< C) :
    ∀ᶠ d : ℕ in atTop, C*Real.sqrt (Real.log d) ≤ replicatedCostBudget d := by
  let t := fun d : ℕ => Real.sqrt (Real.log d)
  have ht : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [eventually_ge_atTop (1:ℕ), ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop (2*C*(1+9*Real.log 244)),
    ht.eventually (Real.isLittleO_log_id_atTop.def (show 0 < 1/(36*C) by positivity))]
    with d hd ht1 hlarge hsmall
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ht2 : (t d)^2 = Real.log d := Real.sq_sqrt (Real.log_nonneg hd1)
  have hl : Real.log (t d) ≤ 1/(36*C) * t d := by
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg ht1),
      abs_of_nonneg (zero_le_one.trans ht1)] using hsmall
  have hL : 0 ≤ Real.log (240+4*Real.log d) := Real.log_nonneg (by linarith [Real.log_nonneg hd1])
  have hl' : Real.log (240+4*Real.log d) ≤ Real.log 244 + 2*Real.log (t d) := by
    have h1 : (1:ℝ) ≤ (t d)^2 := one_le_pow₀ ht1
    calc _ ≤ Real.log (244 * (t d)^2) :=
           Real.log_le_log (by linarith [Real.log_nonneg hd1]) (by linarith only [ht2,h1])
         _ = _ := by rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]; norm_num
  have hlin : 36*C*Real.log (t d) ≤ t d := by
    rw [div_mul_eq_mul_div,one_mul] at hl
    linarith only [(le_div_iff₀ (by positivity : 0 < 36*C)).mp hl]
  have hden : C*(1+9*Real.log (240+4*Real.log d)) ≤ t d := by
    nlinarith only [hlarge,hlin,mul_le_mul_of_nonneg_left hl' hC.le]
  apply (le_div_iff₀ (by linarith only [hL] : 0 < 1+9*Real.log (240+4*Real.log d))).mpr
  change C * t d * _ ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right hden (zero_le_one.trans ht1),ht2]

/-- At fixed Schatten order `4q`, every word whose replicated total cost
fits the logarithmic budget has the desired inverse-polynomial tail. -/
theorem operator_tail_of_replicated_budget {η : ℝ} {A q : ℕ} (hq : 0< q)
    (horder : (A:ℝ)+3 ≤ 4*(q:ℝ)*η) :
    ∀ᶠ d : ℕ in atTop, ∀ (m n : ℕ) (f : DerivationTree →₀ ℝ) (M : ℕ),
      (m:ℝ)/(d:ℝ)^2 ≤ 1 → (∀ t ∈ f.support, |f t| ≤ 5^t.cost) →
      (∀ w : Fin (2*(2*q)*(n+2)) → f.support, ∑ i, (w i).val.cost ≤ M) →
      (M:ℝ) ≤ replicatedCostBudget d →
      gaussianSample d m {v | (d:ℝ)^(-(1/2:ℝ)+η)/16 < ‖randomCollisionPart f (n+1) v‖} ≤
        ENNReal.ofReal ((d:ℝ)^(-(A:ℝ))) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((32:ℝ)^(4*q))]
    with d hd hconst m n f M hm hc hM hMd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd1
  have hb : (240+4*(M:ℝ))^(9*M) ≤ d :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))).trans
      (counting_factor_le_of_cost_le_budget hd hMd)
  have h := operator_tail hd hm hq f hc hM (by positivity : 0 < (d:ℝ)^(-(1/2:ℝ)+η)/16)
  apply h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_pow,←Real.rpow_mul_natCast hd0.le,div_div_eq_mul_div]
  calc
    _ ≤ ((2:ℝ)^(4*q)*(d:ℝ)*(d:ℝ)^(1-2*(q:ℝ)))*16^(4*q)/(d:ℝ)^((-(1/2:ℝ)+η)*(4*q:ℕ)) := by
      gcongr
    _ = (32:ℝ)^(4*q)*(d:ℝ)^(2-4*(q:ℝ)*η) := by
      rw [show (32:ℝ)=2*16 by norm_num,mul_pow]
      rw [show (2-4*(q:ℝ)*η)=1+(1-2*(q:ℝ))-((-(1/2:ℝ)+η)*((4*q:ℕ):ℝ)) by push_cast; ring,
        Real.rpow_sub hd0 (1+(1-2*(q:ℝ))) _,Real.rpow_add hd0 1 (1-2*(q:ℝ)),Real.rpow_one]
      ring
    _ ≤ (d:ℝ)*(d:ℝ)^(2-4*(q:ℝ)*η) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (d:ℝ)^(3-4*(q:ℝ)*η) := by
      rw [show (3-4*(q:ℝ)*η)=1+(2-4*(q:ℝ)*η) by ring,Real.rpow_add hd0,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 (by linarith only [horder])

/-- The maximum retained tree cost at level `s` and Schatten order `4q`. -/
noncomputable def logarithmicLevelCutoff (q s d : ℕ) : ℕ :=
  ⌊replicatedCostBudget d / (4*q*(s+1):ℕ)⌋₊

/-- The enlarged cost truncation of the actual two-sector random collision,
uniform in level and input, has failure at most `d^(-A)`. -/
theorem logarithmic_short_tail {η : ℝ} {A q : ℕ} (hq : 0< q)
    (horder : (A:ℝ)+3 ≤ 4*(q:ℝ)*η) :
    ∀ᶠ d : ℕ in atTop, ∀ (m n : ℕ) (f : DerivationTree →₀ ℝ),
      (m:ℝ)/(d:ℝ)^2 ≤ 1 → (∀ t ∈ f.support, |f t| ≤ 5^t.cost) →
      gaussianSample d m {v | (d:ℝ)^(-(1/2:ℝ)+η)/16 <
        ‖randomCollisionPart (shortInput (logarithmicLevelCutoff q (n+1) d) f) (n+1) v‖} ≤
        ENNReal.ofReal ((d:ℝ)^(-(A:ℝ))) := by
  filter_upwards [operator_tail_of_replicated_budget hq horder,eventually_ge_atTop (1:ℕ)]
    with d h hd m n f hm hc
  let S := logarithmicLevelCutoff q (n+1) d
  let k := 2*(2*q)*(n+2)
  apply h m n _ (k*S) hm
  · intro t ht
    simp only [shortInput,Finsupp.support_filter,Finset.mem_filter] at ht
    simpa only [shortInput,Finsupp.filter_apply,ht.2,ite_true] using hc t ht.1
  · intro w
    apply (Finset.sum_le_sum (g:=fun _ => S) (fun i _ => ?_)).trans_eq (by simp [k])
    have ht := (w i).property
    simp only [shortInput,Finsupp.support_filter,Finset.mem_filter] at ht
    exact ht.2
  · have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hlg := Real.log_nonneg hd1
    have hL := Real.log_nonneg (show 1 ≤ 240+4*Real.log d by linarith only [hlg])
    have hp : 0 < (k:ℝ) := by dsimp only [k]; positivity
    have hB : 0 ≤ replicatedCostBudget d := div_nonneg hlg (by linarith only [hL])
    have hS := Nat.floor_le (div_nonneg hB hp.le)
    have hk : 4*q*(n+1+1) = k := by dsimp [k]; ring
    change (⌊replicatedCostBudget d / (k:ℝ)⌋₊ : ℝ) ≤ _ at hS
    rw [Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ hp).mp (by simpa only [S,logarithmicLevelCutoff,hk] using hS)

end EllipsoidFitting.Roadmap.ShortCollision

end
