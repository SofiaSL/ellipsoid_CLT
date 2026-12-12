import graph.polynomial.collision.large_deficit
import quantitative.polynomial
import graph.actual.collision
import graph.recovered
import graph.critical.zero_circle_root

/-!
# Critical fourth

This module collects the following parts, each in its own section:

- `deficit_reduction`: The signed fourth moment after discarding large-deficit diagrams
- `critical_fourth`: Native fourth-moment diagrams at deficit two
-/

/-! ## `deficit_reduction` -/

section

/-! # The signed fourth moment after discarding large-deficit diagrams -/

open Filter MeasureTheory Matrix Topology
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion ActualMixedCollision _root_.EllipsoidFitting.Graph.HorizontalJoin HorizontalChainMoments

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

/-- A signed term of the native collision fourth moment, including its literal
sector restrictions and the isolated-pair exclusion from Gaussian centering. -/
noncomputable def collisionFourthTerm {n : ℕ} (d m : ℕ) {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))) : ℝ :=
  let flip := alternatingFlip 2
  if recoveredPatternSector X.trees C flip X.pattern ∧
    Disjoint (uniformBlockMarks (fun i => if C i then {none} else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) X.witness)
  then (∏ i, f (X.trees i))*actualWickLabelFactor X.trees d m X.pattern else 0

/-- Every nonzero fourth-moment Wick term loses at least two dimensions. -/
theorem collisionFourthTerm_deficit {n d m : ℕ} (hd : 0< d) {f : DerivationTree →₀ ℝ}
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (h : collisionFourthTerm d m C X ≠ 0) : 2 ≤ dimensionDeficit X.trees X.pattern := by
  dsimp only [collisionFourthTerm] at h
  split_ifs at h with hs
  · have hz := dimensionDeficit_nonneg X.trees d X.pattern (overlapMoment_ne_zero_of_witness X.trees hd X.pattern X.witness)
    let Dv := ∑ i, (Shapes X.trees i).vertexCount
    let z := dimensionDeficit X.trees X.pattern
    have he : dimensionDeficit X.trees X.pattern=(z.toNat:ℤ) := (Int.toNat_of_nonneg hz).symm
    have hp := ActualOrientedIntervals.recoveredPatternSector_survivor_property (q:=2) (Dv:=Dv) f hd X C (alternatingFlip 2)
      hs.1 hs.2 (right_ne_zero_of_mul h) he (fun i => Finset.single_le_sum (f:=fun i => (Shapes X.trees i).vertexCount) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    let I := (encodeOrientedReferenceMarkedSurvivor (q:=2) hd ⟨X,hp⟩).1.2.1
    have hI : 2 ≤ I.val.val := I.property
    have hmax : I.val.val < z.toNat+1 := I.val.isLt
    omega
  · exact False.elim (h rfl)

private theorem sector_fourth_eq {n d m : ℕ} (f : DerivationTree →₀ ℝ) (C : Fin 4 → Bool) :
    (∫ v : Fin m → Fin d → ℝ, (List.ofFn (fun i : Fin 4 => orientedMatrix
      (randomCollisionLevel f n (C i) v) (alternatingFlip 2 i))).prod.trace ∂gaussianSample d m) =
    ∑ X : SupportedOriginalWickInput f (4*(n+2)), collisionFourthTerm d m C X := by
  rw [integral_trace_randomCollisionLevel_product_eq_original_words, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_trace_recovered_mixed_sectors _ _ _ (by omega), Fintype.sum_sigma,
    Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only [collisionFourthTerm]
  by_cases hp : recoveredPatternSector (fun i => (w i).val) C (alternatingFlip 2) p
  · rw [ite_eq_left hp,partiallyCenteredOverlapWeight_eq_actual_surviving_wicks,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro W _
    simp only [SupportedOriginalWickInput.trees,SupportedOriginalWickInput.pattern,SupportedOriginalWickInput.witness]
    split_ifs <;> simp_all
  · simp [hp, SupportedOriginalWickInput.pattern]

theorem collision_fourth_eq_wick_sum {d m : ℕ} (f : DerivationTree →₀ ℝ) (n : ℕ) :
    (∫ v : Fin m → Fin d → ℝ, let A := randomCollisionPart f (n+1) v
       ((A*A.transpose)^2).trace ∂gaussianSample d m) =
      ∑ C : Fin 4 → Bool, ∑ X : SupportedOriginalWickInput f (4*(n+2)), collisionFourthTerm d m C X := by
  let flip := alternatingFlip 2
  have he (v : Fin m → Fin d → ℝ) :
      ((randomCollisionPart f (n+1) v * (randomCollisionPart f (n+1) v).transpose)^2).trace =
      ∑ C : Fin 4 → Bool, (List.ofFn (fun i => orientedMatrix (randomCollisionLevel f n (C i) v) (flip i))).prod.trace := by
    rw [←product_alternatingMatrix]
    have hadd (i : Fin 4) : orientedMatrix (randomCollisionPart f (n+1) v) (flip i) =
        ∑ b : Bool, orientedMatrix (randomCollisionLevel f n b v) (flip i) := by
      rw [← orientedMatrix_sum]
      congr 1
      simp [randomCollisionLevel, randomCollisionPart, add_comm]
    change (List.ofFn (fun i : Fin 4 => orientedMatrix (randomCollisionPart f (n+1) v) (flip i))).prod.trace = _
    simp_rw [hadd]
    rw [matrixProduct_sum,Matrix.trace_sum]
  simp_rw [he]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl (fun C _ => sector_fourth_eq _ _)
  · intro C _
    apply (matrixProduct_trace_isPolyFn _ (fun i j k => ?_)).integrable
    cases flip i <;> simp only [orientedMatrix,Bool.false_eq_true,ite_false,ite_true,Matrix.transpose_apply] <;>
      apply randomCollisionLevel_isPolyFn

/-- Signed fourth trace contribution from just the diagrams whose dimension
loss does not pay the absolute code count at their own total word cost. -/
noncomputable def unpaidCollisionFourthMoment (d m J : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ s ∈ Finset.Ico 1 J, ∑ C : Fin 4 → Bool,
    ∑ X : SupportedOriginalWickInput f (4*(s-1+2)),
      if PaidCollisionDeficit d X then 0 else collisionFourthTerm d m C X

theorem collisionFourthTerm_abs_le {n d m : ℕ} (f : DerivationTree →₀ ℝ)
    (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2))) :
    |collisionFourthTerm d m C X| ≤ supportedOriginalWickWeight d m X := by
  dsimp only [collisionFourthTerm,supportedOriginalWickWeight]
  split_ifs
  · rw [abs_mul, Finset.abs_prod, abs_of_nonneg (actualWickLabelFactor_nonneg _ _ _ _)]
  · simp only [abs_zero]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (actualWickLabelFactor_nonneg _ _ _ _)

/-- All paid diagrams of the actual signed sum of the two sectors can be
removed simultaneously. Fourth-moment cross-terms retain their signs. -/
theorem collisionFourthMoment_sub_unpaid_le {d m J S : ℕ} (f : DerivationTree →₀ ℝ)
    (hd : 1 ≤ d) (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1)
    (hc : ∀ t ∈ f.support, |f t| ≤ 5^t.cost) (hS : ∀ t ∈ f.support, t.cost ≤ S) :
    |randomCollisionFourthMoment d m J f - unpaidCollisionFourthMoment d m J f| ≤
      (J:ℝ)*16*((4*(J+1)*S+1:ℕ):ℝ)*(d:ℝ)^(-(7/25:ℝ)) := by
  classical
  let M := 4*(J+1)*S
  let x := (M+1:ℕ)*(d:ℝ)^(-(7/25:ℝ))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hlevel (s : ℕ) (hs : s∈Finset.Ico 1 J) (C : Fin 4 → Bool) :
      |(∑ X : SupportedOriginalWickInput f (4*(s-1+2)), collisionFourthTerm d m C X) -
       (∑ X : SupportedOriginalWickInput f (4*(s-1+2)), if PaidCollisionDeficit d X then 0 else collisionFourthTerm d m C X)| ≤ x := by
    let k := 4*(s-1+2)
    have hcost (w : Fin k → f.support) : ∑ i, (w i).val.cost ≤ M := by
      calc
        _ ≤ ∑ _i : Fin k, S := Finset.sum_le_sum (fun i _ => hS _ (w i).property)
        _ ≤ _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
          apply Nat.mul_le_mul_right
          dsimp [k]
          have hh := (Finset.mem_Ico.mp hs).2
          omega
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (paidCollisionDeficitMass_le f hd hm hcost hc)
    apply Finset.sum_le_sum
    intro X _
    split_ifs with h <;> simp_all [collisionFourthTerm_abs_le]
  unfold randomCollisionFourthMoment unpaidCollisionFourthMoment
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _s ∈ Finset.Ico 1 J, 16*x := by
      apply Finset.sum_le_sum
      intro s hs
      have he : s-1+1 = s := Nat.sub_add_cancel (Finset.mem_Ico.mp hs).1
      have h := collision_fourth_eq_wick_sum (d:=d) (m:=m) f (s-1)
      dsimp only at h
      rw [he] at h
      rw [h,←Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply (Finset.sum_le_sum (fun C _ => hlevel s hs C)).trans_eq
      simp [Fintype.card_pi, Finset.prod_const]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul,Nat.card_Ico]
      have hJ : ((J-1:ℕ):ℝ) ≤ J := by exact_mod_cast Nat.sub_le J 1
      calc
        _ ≤ (J:ℝ)*(16*x) := mul_le_mul_of_nonneg_right hJ (by positivity)
        _ = _ := by dsimp [x,M]; ring

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

namespace EllipsoidFitting.Quantitative.polynomialWitness
open EllipsoidFitting.Graph EllipsoidFitting.Graph.ProperRecursion
  EllipsoidFitting.Graph.HorizontalJoin EllipsoidFitting.Graph.OriginalEstimatesProof EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

local notation "K" => polynomialDegree
local notation "J" => polynomialEscapeLength K

private noncomputable def collisionCostCap (d : ℕ) : ℕ := 4*(J d+1)*polynomialWitness.size d

private theorem collision_cost_cap_le :
    ∀ᶠ d : ℕ in atTop, 240+4*(collisionCostCap d : ℝ) ≤ (d:ℝ)^(1/100:ℝ) := by
  let C : ℝ := 240+16*500000*(2048*polynomialSizeCutoff+1)
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/60000)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/120000)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.bound (by norm_num : (0:ℝ)<1), hlarge.eventually_ge_atTop C,
    eventually_ge_atTop (1:ℕ)] with d hlog hc hd
  let x := (d:ℝ)^polynomialExponent
  let y := (d:ℝ)^(1/60000:ℝ)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := zero_lt_one.trans_le hd1
  have hx : 1 ≤ x := Real.one_le_rpow hd1 (by norm_num)
  have hy : 1 ≤ y := Real.one_le_rpow hd1 (by norm_num)
  have hlogd : Real.log (d:ℝ) ≤ y := by
    simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hd1),
      Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), one_mul] using hlog
  have hlog' : Real.log ((d:ℝ)+1) ≤ 2*y := by
    have hh := Real.log_le_log (show 0 < (d:ℝ)+1 by positivity) (show (d:ℝ)+1 ≤ 2*d by linarith)
    rw [Real.log_mul (by norm_num) hp.ne'] at hh
    linarith only [hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),hlogd,hy]
  have hk : (K d:ℝ) ≤ 2048*x := (polynomialDegree.bounds hd).2
  have hD : 12*(K d:ℝ)+2 ≤ 24578*x := by linarith only [hk,hx]
  have hJ : (J d:ℝ)+1 ≤ 500000*(x*y) := by
    have hl := polynomialEscapeLength_le K d
    have hl0 : 0 ≤ Real.log ((d:ℝ)+1) := Real.log_nonneg (by linarith)
    have he := mul_le_mul hD (show 2+8*Real.log ((d:ℝ)+1) ≤ 18*y by linarith only [hlog',hy])
      (by positivity) (by positivity)
    nlinarith only [hl,he,one_le_mul_of_one_le_of_one_le hx hy]
  have hs := (localizedSizeCutoff_bounds polynomialWitness.cutoff_pos.le (K d)).2
  change (polynomialWitness.size d:ℝ) ≤ polynomialSizeCutoff*(K d:ℝ)+1 at hs
  have hC0 : 0 ≤ polynomialSizeCutoff := by norm_num [polynomialSizeCutoff]
  have hS : (polynomialWitness.size d:ℝ) ≤ (2048*polynomialSizeCutoff+1)*x := by
    linarith only [hs,mul_le_mul_of_nonneg_left hk hC0,hx]
  have he : x*y*x=(d:ℝ)^(polynomialExponent+1/60000+polynomialExponent) := by
    dsimp only [x,y]
    rw [←Real.rpow_add hp,←Real.rpow_add hp]
  have hl : 240+4*(collisionCostCap d:ℝ) ≤ C*(x*y*x) := by
    dsimp only [collisionCostCap,C]
    push_cast
    have hh := mul_le_mul hJ hS (Nat.cast_nonneg _) (by positivity)
    have hxyp := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hx hy) hx
    nlinarith only [hh,hxyp]
  rw [he] at hl
  apply hl.trans
  have hc' : C ≤ (d:ℝ)^(1/120000:ℝ) := hc
  calc
    _ ≤ (d:ℝ)^(1/120000:ℝ) * (d:ℝ)^(polynomialExponent+1/60000+polynomialExponent) :=
      mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hp.le _)
    _ = (d:ℝ)^capExponent := by
      rw [←Real.rpow_add hp]; congr 1; unfold capExponent; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd1 capExponent_le

/-- At every mode of the polynomial certificate the high-deficit cone
`4 Δ ≥ R` is among the discarded diagrams whenever `Δ ≥ 2`. -/
theorem eventually_large_deficit_paid (c : ℕ → ℕ → ℝ) :
    ∀ᶠ d in atTop, ∀ s ∈ Finset.Ico 1 (J d), ∀ X : SupportedOriginalWickInput
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) (4*(s-1+2)),
      LargeCollisionDeficit X → PaidCollisionDeficit d X := by
  filter_upwards [eventually_ge_atTop (1:ℕ),collision_cost_cap_le] with d hd hcap s hs X h
  apply h.paid hd (M:=collisionCostCap d)
  · have hrows : ∀ i, (X.trees i).cost ≤ polynomialWitness.size d :=
      fun i => retained_support_cost _ _ _ _ _ (X.1 i).property
    apply (Finset.sum_le_sum (fun i _ => hrows i)).trans
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    apply Nat.mul_le_mul_right
    have hh := (Finset.mem_Ico.mp hs).2
    omega
  · apply (pow_le_pow_left₀ (by positivity) hcap 100).trans_eq
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg d)]
    norm_num

/-- The full fourth moment and the signed sum of the unpaid diagrams
differ by little-o of the inverse twentieth power of degree on either
calibrated family. -/
theorem unpaid_fourth_error (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (hm : ∀ᶠ d in atTop, (m d:ℝ)/(d:ℝ)^2 ≤ 1) (hc : ∀ᶠ d in atTop, ∀ j, |c d j| ≤ 5) :
    Tendsto (fun d => let f := retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)
      (K d:ℝ)^20*(randomCollisionFourthMoment d (m d) (J d) f-unpaidCollisionFourthMoment d (m d) (J d) f))
      atTop (𝓝 0) := by
  have hlim := ((tendsto_rpow_neg_atTop deficitDecay_pos).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (2048^20*16)
  rw [mul_zero] at hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [hm,hc,eventually_ge_atTop (1:ℕ),collision_cost_cap_le,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d hm hc hd hcap hk
  let f := retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)
  let M := collisionCostCap d
  let b := (d:ℝ)^(1/100:ℝ)
  have hb : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hs := (localizedSizeCutoff_bounds polynomialWitness.cutoff_pos.le (K d)).1
  change polynomialSizeCutoff*(K d:ℝ) ≤ (polynomialWitness.size d:ℝ) at hs
  have hsize : 1 ≤ polynomialWitness.size d := by
    have h1 : (1:ℝ) ≤ polynomialWitness.size d :=
      (one_le_mul_of_one_le_of_one_le (by norm_num [polynomialSizeCutoff]) (by exact_mod_cast hk)).trans hs
    exact_mod_cast h1
  have hJM : (J d:ℝ) ≤ M := by
    exact_mod_cast (show J d ≤ 4*(J d+1)*polynomialWitness.size d by
      exact (by omega : J d ≤ 4*(J d+1)).trans (Nat.le_mul_of_pos_right _ hsize))
  have hMb : (M+1:ℕ) ≤ b := by
    push_cast
    change 240+4*(M:ℝ) ≤ b at hcap
    linarith only [hcap,Nat.cast_nonneg (α:=ℝ) M]
  have hJb : (J d:ℝ) ≤ b := hJM.trans (by exact_mod_cast (Nat.le_succ M) : (M:ℝ) ≤ (M+1:ℕ)) |>.trans hMb
  have hmoment := @collisionFourthMoment_sub_unpaid_le d (m d) (J d) (polynomialWitness.size d) f hd hm
    (retained_coefficient_abs_le _ _ _ _ hc) (retained_support_cost _ _ _ _)
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_right hJb (by norm_num : (0:ℝ)≤16)) hMb
    (Nat.cast_nonneg _) (by positivity)
  have he := mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (Nat.cast_nonneg d) (-(7/25:ℝ)))
  change |randomCollisionFourthMoment d (m d) (J d) f-unpaidCollisionFourthMoment d (m d) (J d) f| ≤
    (J d:ℝ)*16*((M+1:ℕ):ℝ)*(d:ℝ)^(-(7/25:ℝ)) at hmoment
  have hk20 := pow_le_pow_left₀ (Nat.cast_nonneg (K d) : (0:ℝ) ≤ _) (polynomialDegree.bounds hd).2 20
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (K d)) 20)]
  apply (mul_le_mul hk20 (hmoment.trans he) (abs_nonneg _) (by positivity)).trans_eq
  rw [mul_pow,←Real.rpow_natCast ((d:ℝ)^polynomialExponent),←Real.rpow_mul hdp.le]
  dsimp only [b]
  have hid : (d:ℝ)^(polynomialExponent*(20:ℕ))*(d:ℝ)^(1/100:ℝ)*(d:ℝ)^(1/100:ℝ)*(d:ℝ)^(-(7/25:ℝ)) =
      (d:ℝ)^(-deficitDecay) := by
    rw [←Real.rpow_add hdp,←Real.rpow_add hdp,←Real.rpow_add hdp]
    congr 1; unfold deficitDecay; push_cast; ring
  change _ = (2048^20*16:ℝ)*(d:ℝ)^(-deficitDecay)
  rw [←hid]
  ring

/-- The surviving deficit pays for all costs up to a growing cutoff of
order `log d / log log d`, uniformly over words and levels. -/
theorem paid_of_cost_le_log_div_log {d k : ℕ} (hd : 1 ≤ d)
    {f : DerivationTree →₀ ℝ} (X : SupportedOriginalWickInput f k)
    (hz : 2 ≤ dimensionDeficit X.trees X.pattern)
    (hcost : (∑ i, (X.trees i).cost : ℕ) ≤
      2 * Real.log d / (27 * (1 + Real.log (240 + 4 * Real.log d)))) :
    PaidCollisionDeficit d X := by
  let R := ∑ i, (X.trees i).cost
  let L := Real.log (d : ℝ)
  let P := 1 + Real.log (240 + 4*L)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0:ℝ) < d := zero_lt_one.trans_le hd'
  have hL : 0 ≤ L := Real.log_nonneg hd'
  have hP : 1 ≤ P := by
    dsimp only [P]
    linarith only [Real.log_nonneg (by linarith only [hL] : 1 ≤ 240+4*L)]
  have hbudget : (R:ℝ) * (27*P) ≤ 2*L :=
    (le_div_iff₀ (by linarith only [hP] : 0 < 27*P)).mp hcost
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg _
  have hR : (R:ℝ) ≤ L := by
    nlinarith only [hbudget, mul_le_mul_of_nonneg_left hP hR0, hR0]
  have hbase : 0 < 240+4*(R:ℝ) := by positivity
  have hlog : Real.log (240+4*(R:ℝ)) ≤ P :=
    (Real.log_le_log hbase (show 240+4*(R:ℝ) ≤ 240+4*L by linarith only [hR])).trans
      (by dsimp only [P]; linarith)
  have hz' : (2:ℝ) ≤ dimensionDeficit X.trees X.pattern := by exact_mod_cast hz
  refine ⟨hz, ?_⟩
  have hold : (240+4*(R:ℝ))^(9*R) ≤ (d:ℝ)^((dimensionDeficit X.trees X.pattern:ℝ)/3) := by
    apply (Real.log_le_log_iff (pow_pos hbase _) (Real.rpow_pos_of_pos hdp _)).mp
    rw [Real.log_pow, Real.log_rpow hdp]
    push_cast
    change 9*(R:ℝ)*Real.log (240+4*(R:ℝ)) ≤ ((dimensionDeficit X.trees X.pattern:ℝ)/3)*L
    nlinarith only [mul_le_mul_of_nonneg_left hlog hR0, hbudget,
      mul_le_mul_of_nonneg_left hz' hL]
  exact hold.trans (Real.rpow_le_rpow_of_exponent_le hd' (by linarith only [hz']))

/-- Each fixed total-cost stratum in the fourth collision expansion is
eventually paid throughout its surviving deficit range. -/
theorem eventually_fixed_cost_paid (R : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ {f : DerivationTree →₀ ℝ} {k : ℕ} (X : SupportedOriginalWickInput f k),
      (∑ i, (X.trees i).cost) ≤ R → 2 ≤ dimensionDeficit X.trees X.pattern → PaidCollisionDeficit d X := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually_ge_atTop ((240+4*(R:ℝ))^(9*R))]
    with d hd hh f k X hR hz
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  let r := ∑ i, (X.trees i).cost
  have hbase : 240+4*(r:ℝ) ≤ 240+4*(R:ℝ) := by gcongr
  refine ⟨hz,?_⟩
  apply le_trans (pow_le_pow_left₀ (by positivity) hbase (9*r))
  apply le_trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) R] : (1:ℝ) ≤ 240+4*(R:ℝ)) (Nat.mul_le_mul_left 9 hR))
  exact hh.trans (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith only [show (2:ℝ) ≤ dimensionDeficit X.trees X.pattern by exact_mod_cast hz]))

/-- The remaining signed Wick sum suffices for the actual horizontal
concentration hypothesis of the polynomial threshold. -/
theorem horizontal_collision_of_unpaid_fourth (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (hm : ∀ᶠ d in atTop, (m d:ℝ)/(d:ℝ)^2 ≤ 1) (hc : ∀ᶠ d in atTop, ∀ j, |c d j| ≤ 5)
    (hu : Tendsto (fun d => (K d:ℝ)^20 * unpaidCollisionFourthMoment d (m d) (J d)
      (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d))) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (J d),
      polynomialCollisionRadius K d/2 < ‖randomCollisionPart
        (retained (c d) (K d) (12*K d+2) (polynomialWitness.size d)) s v‖}) atTop (𝓝 0) := by
  apply polynomial_random_collision_of_fourth
  have h := (unpaid_fourth_error m c hm hc).add hu
  rw [zero_add] at h
  apply h.congr'
  exact .of_forall fun d => by dsimp; ring

end EllipsoidFitting.Quantitative.polynomialWitness

end

/-! ## `critical_fourth` -/

section

/-! # Native fourth-moment diagrams at deficit two -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative MinimalMarkedWick ActualOrientedIntervals ActualMixedCollision

private theorem setoid_eq_of_same_class_count {α : Type*} [Finite α] {r s : Setoid α}
    (h : r ≤ s) (hcard : Nat.card (Quotient r) ≤ Nat.card (Quotient s)) : r = s := by
  have hinj := ((quotientProjection_surjective h).bijective_of_nat_card_le hcard).1
  apply le_antisymm h
  intro a b hab
  apply Quotient.exact
  exact hinj (show quotientProjection h (Quotient.mk r a) = quotientProjection h (Quotient.mk r b)
    from Quotient.sound hab)

/-- A surviving term at the lowest fourth-moment deficit is exactly its
marked Wick quotient. Each of the four copies contains a unique middle
step, whose separator consists of one square or two circles. -/
theorem collisionFourthTerm_critical {n d m : ℕ} (hd : 0 < d)
    {f : DerivationTree →₀ ℝ} (C : Fin 4 → Bool) (X : SupportedOriginalWickInput f (4*(n+2)))
    (hterm : collisionFourthTerm d m C X ≠ 0) (hdef : dimensionDeficit X.trees X.pattern = 2) :
    (∃ code : Fin 4 → LiteralIntervalMarkCode (n+1) (∑ i, (Shapes X.trees i).vertexCount),
      ∃ hM : (rectangularEndpointMarkFamily (alternatingFlip 2) code X.trees).Realized X.pattern,
        MinimalMarkedWick.pattern X.witness _ hM = X.pattern) ∧
    middleStepCount X.pattern = 4 ∧
    (∀ c : Fin 4, ∃! i, referenceRectangularCopy 2 n i = c ∧ MiddleBlockStep X.pattern i) ∧
    ∀ i, MiddleBlockStep X.pattern i →
      ((middleSquares X.pattern i).card = 1 ∧ (middleCircles X.pattern i).card = 0) ∨
      ((middleSquares X.pattern i).card = 0 ∧ (middleCircles X.pattern i).card = 2) := by
  classical
  dsimp only [collisionFourthTerm] at hterm
  split_ifs at hterm with hsector
  case neg => exact (hterm rfl).elim
  let Dv := ∑ i, (Shapes X.trees i).vertexCount
  have hp := recoveredPatternSector_survivor_property (q := 2) (δ := 2) (Dv := Dv)
    f hd X C (alternatingFlip 2) hsector.1 hsector.2 (right_ne_zero_of_mul hterm) hdef
    (fun i => Finset.single_le_sum (f := fun i => (Shapes X.trees i).vertexCount)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  obtain ⟨code, hM, hgap, _⟩ := hp.marked
  let M := rectangularEndpointMarkFamily (alternatingFlip 2) code X.trees
  let p := MinimalMarkedWick.pattern X.witness M hM
  change ∀ c, ∃ i, referenceRectangularCopy 2 n i = c ∧ MiddleBlockStep p i at hgap
  have hmoment := overlapMoment_ne_zero_of_witness X.trees hd p (MinimalMarkedWick.witness X.witness M hM)
  have hlower := traceOrder_le_dimensionDeficit_of_copy_S_steps X.trees d p hmoment
    (referenceRectangularCopy 2 n) hgap
  have hcost := dimensionDeficit_sub_pattern X.trees X.witness M hM
  change dimensionDeficit X.trees X.pattern - dimensionDeficit X.trees p =
    (weightedClassLoss p X.pattern : ℤ) at hcost
  have hloss : weightedClassLoss p X.pattern = 0 := by omega
  have hsame : p = X.pattern := by
    unfold weightedClassLoss at hloss
    apply traceOverlapPattern_ext
    · exact setoid_eq_of_same_class_count (squareSetoid_le X.witness M hM) (by omega)
    · exact setoid_eq_of_same_class_count (circleSetoid_le X.witness M hM) (by omega)
  rw [hsame] at hgap
  have hl := card_copies_le_middleStepCount X.pattern (referenceRectangularCopy 2 n) hgap
  have hu := middleStepCount_le_twice_deficit X.trees d X.pattern hp.nonzero
  rw [Fintype.card_fin] at hl
  have hcount : middleStepCount X.pattern = 4 := by omega
  refine ⟨⟨code, hM, hsame⟩, hcount, ?_, ?_⟩
  · let owner (i : {s // MiddleBlockStep X.pattern s}) := referenceRectangularCopy 2 n i.val
    have hsurj : Function.Surjective owner := by
      intro c
      obtain ⟨i, hic, hi⟩ := hgap c
      exact ⟨⟨i, hi⟩, hic⟩
    have hcard : Fintype.card {s // MiddleBlockStep X.pattern s} = Fintype.card (Fin 4) := by
      simpa only [Fintype.card_subtype, Fintype.card_fin, middleStepCount] using hcount
    have hinj := ((Fintype.bijective_iff_surjective_and_card owner).2 ⟨hsurj,hcard⟩).1
    intro c
    obtain ⟨i, hic, hi⟩ := hgap c
    refine ⟨i, ⟨hic, hi⟩, ?_⟩
    rintro j ⟨hjc, hj⟩
    exact congrArg Subtype.val (hinj (a₁ := ⟨j,hj⟩) (a₂ := ⟨i,hi⟩) (hjc.trans hic.symm))
  · exact S_step_middle_cases_of_critical X.trees d X.pattern hp.nonzero (by rw [hcount,hdef]; norm_num)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
