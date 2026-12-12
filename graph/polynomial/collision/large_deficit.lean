import quantitative.polynomial
import graph.horizontal.source_small_failure
import graph.polynomial.spectral_escape
import graph.actual.collision
import graph.fixed.word
import graph.cost
import graph.polynomial.random_collision_mean

/-!
# Large deficit

This module collects the following parts, each in its own section:

- `bias`: The first collision bias of the polynomial-degree witnesses
- `large_deficit`: Large dimension deficits in the polynomial-degree collision expansion
-/

/-! ## `bias` -/

section

/-! # The first collision bias of the polynomial-degree witnesses

The exact signed covariance gives a radius of order `K⁻⁶` for the mean of the
complete second-mode discrepancy on both calibrated Gaussian samples.
-/

open Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open Quantitative ProperRecursion


private theorem eventually_defect_bound : ∀ᶠ d in atTop,
    polynomialWitness.defect d * (polynomialDegree d : ℝ)^6 ≤ 1/2 := by
  have h := polynomialWitness.defect_fourth_isLittleO_slack.def (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [h, polynomialDegree.tendsto_degree.eventually_ge_atTop 1] with d he hk
  have hk1 : (1 : ℝ) ≤ polynomialDegree d := by exact_mod_cast hk
  let K : ℝ := polynomialDegree d
  have hk0 : 0 < K := zero_lt_one.trans_le hk1
  change ‖polynomialWitness.defect d * (12*K + 3)^4‖ ≤ 1/2 * ‖K^(-(3:ℝ))‖ at he
  rw [Real.norm_of_nonneg (mul_nonneg (polynomialWitness.defect_nonneg d) (by positivity)),
    Real.norm_of_nonneg (Real.rpow_nonneg hk0.le _), Real.rpow_neg hk0.le, Real.rpow_ofNat,
    ← div_eq_mul_inv] at he
  have h := (le_div_iff₀ (pow_pos hk0 3)).mp he
  have hl : K^3 ≤ (12*K+3)^4 :=
    (pow_le_pow_right₀ hk1 (by decide : 3 ≤ 4)).trans (pow_le_pow_left₀ hk0.le (by linarith) 4)
  calc
    _ = (polynomialWitness.defect d * K^3) * K^3 := by change _ * K^6 = _; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (polynomialWitness.defect_nonneg d))
      (pow_nonneg hk0.le 3)).trans h

private theorem eventually_label_bound : ∀ᶠ d in atTop,
    (((3*polynomialWitness.size d+1 : ℕ) : ℝ)^2 / d) * (polynomialDegree d : ℝ)^6 ≤ 1/4 := by
  let C := 3*polynomialSizeCutoff+4
  have hC : 0 < C := by norm_num [C, polynomialSizeCutoff]
  have h := (polynomialDegree.pow_div_dimension 5 (t := 1) (by norm_num)).def
    (show 0 < (1/4 : ℝ)/C^2 by positivity)
  filter_upwards [h, polynomialDegree.tendsto_degree.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with d he hk hd
  let K : ℝ := polynomialDegree d
  have hk1 : 1 ≤ K := by dsimp [K]; exact_mod_cast hk
  have hk0 : 0 < K := zero_lt_one.trans_le hk1
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  change ‖K^5/(d : ℝ)^(1:ℝ)‖ ≤ (1/4)/C^2 * ‖K^(-(3:ℝ))‖ at he
  rw [Real.rpow_one, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_neg hk0.le, Real.rpow_ofNat, ← div_eq_mul_inv] at he
  have hh := (le_div_iff₀ (sq_pos_of_pos hC)).mp ((le_div_iff₀ (pow_pos hk0 3)).mp he)
  have hsize := (localizedSizeCutoff_bounds (le_of_lt polynomialWitness.cutoff_pos) (polynomialDegree d)).2
  change (polynomialWitness.size d : ℝ) ≤ polynomialSizeCutoff*K+1 at hsize
  have hs : ((3*polynomialWitness.size d+1 : ℕ) : ℝ) ≤ C*K := by
    push_cast
    dsimp only [C]
    linarith
  calc
    _ ≤ ((C*K)^2 / (d : ℝ))*K^6 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs _) hd0.le) (by positivity)
    _ = (K^5/d*K^3)*C^2 := by ring
    _ ≤ _ := hh

private theorem eventually_samples_ge_dimension :
    ∀ᶠ d : ℕ in atTop, d ≤ polynomialWitness.sampleMinus d ∧ d ≤ polynomialWitness.samplePlus d := by
  have hw := polynomialWitness.slack_tendsto.const_mul polynomialWitness.width
  rw [mul_zero] at hw
  filter_upwards [hw.eventually_le_const (by norm_num : (0:ℝ) < 1/2), polynomialWitness.parameters,
      eventually_ge_atTop (8 : ℕ)] with d hw hp hd
  rcases hp with ⟨_, _, hminus, _, _, hγ, _⟩
  change (1 - polynomialWitness.width * inverseDegreeCube polynomialDegree d)*(d : ℝ)^2/4 ≤ polynomialWitness.sampleMinus d at hminus
  have hd8 : (8 : ℝ) ≤ d := by exact_mod_cast hd
  have hmin : (d : ℝ)^2/8 ≤ polynomialWitness.sampleMinus d := by
    linarith only [hminus, mul_le_mul_of_nonneg_right hw (sq_nonneg (d : ℝ))]
  have hplus := hγ.1
  change (1/2 : ℝ) < 2*(polynomialWitness.samplePlus d : ℝ)/(d : ℝ)^2 at hplus
  have hp := (lt_div_iff₀ (by positivity : 0 < (d : ℝ)^2)).mp hplus
  have hs : (d : ℝ) ≤ (d : ℝ)^2/8 := by nlinarith only [mul_le_mul_of_nonneg_right hd8 (Nat.cast_nonneg (α:=ℝ) d)]
  exact ⟨by exact_mod_cast hs.trans hmin, by exact_mod_cast (show (d : ℝ) ≤ polynomialWitness.samplePlus d by linarith)⟩

/-- Both actual Gaussian mean matrices at the first collision have radius at most
`K⁻⁶`, one power smaller than the uniform `K⁻⁵` collision target. -/
theorem polynomial_witness_second_mode_bias : ∀ᶠ d : ℕ in atTop,
    QFBound (semicircleBias d (polynomialWitness.sampleMinus d) (polynomialWitness.primalExpansion d) 2)
        ((polynomialDegree d : ℝ)^(-(6 : ℝ))) ∧
    QFBound (semicircleBias d (polynomialWitness.samplePlus d) (polynomialWitness.dualExpansion d) 2)
        ((polynomialDegree d : ℝ)^(-(6 : ℝ))) := by
  filter_upwards [eventually_defect_bound, eventually_label_bound, eventually_samples_ge_dimension,
    polynomialWitness.eventually_primal_variance, polynomialWitness.eventually_dual_variance,
    polynomialDegree.tendsto_degree.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)]
    with d hdef hlabel hm hvp hvd hk hd
  let V := 3*polynomialWitness.size d+1
  let K : ℝ := polynomialDegree d
  have hK1 : 1 ≤ K := by dsimp [K]; exact_mod_cast hk
  have hK : 0 < K := zero_lt_one.trans_le hK1
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdef0 : polynomialWitness.defect d ≤ 1/2 :=
    (le_mul_of_one_le_right (polynomialWitness.defect_nonneg d) (one_le_pow₀ hK1 (n := 6))).trans hdef
  have aux (m : ℕ) (f : DerivationTree →₀ ℝ) (hm : d ≤ m)
      (hs : ∀ t ∈ f.support, t.cost ≤ polynomialWitness.size d)
      (hv : 1-polynomialWitness.defect d ≤ leadingVariance (aspect d m) f ∧ leadingVariance (aspect d m) f ≤ 1) :
      QFBound (semicircleBias d m f 2) (K^(-(6 : ℝ))) := by
    have hdim : (d:ℝ) ≤ m := by exact_mod_cast hm
    have hr : (m:ℝ)/(d:ℝ)^2 = aspect d m / 2 := by unfold aspect; ring
    have hsize (t : DerivationTree) (ht : t ∈ f.support) : (Cactus.encode t).toShape.vertexCount ≤ V := by
      rw [Cactus.encode_vertexCount]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hs t ht)) _
    refine (semicircleBias_two_QFBound_of_variance f (by omega) (by omega) hr hsize
      (by linarith only [hv.1,hdef0]) hv.1 hv.2).mono ?_
    have hm' := div_le_div_of_nonneg_left (sq_nonneg (V : ℝ)) hd0 hdim
    have hscale := mul_le_mul_of_nonneg_right hm' (pow_nonneg hK.le 6)
    rw [Real.rpow_neg hK.le, Real.rpow_ofNat, ← one_div]
    apply (le_div_iff₀ (pow_pos hK _)).mpr
    change ((V : ℝ)^2/d)*K^6 ≤ 1/4 at hlabel
    change polynomialWitness.defect d*K^6 ≤ 1/2 at hdef
    linarith only [hdef,hlabel,hscale]
  exact ⟨aux _ _ hm.1 (retained_support_cost _ _ _ _) hvp,
    aux _ _ hm.2 (retained_support_cost _ _ _ _) hvd⟩

/-- A uniform centered fluctuation probability suffices for the raw collision event.
Only the first level contributes any bias. -/
theorem polynomial_collision_failure_of_centered {J : ℕ → ℕ} (m : ℕ → ℕ) (f : ℕ → DerivationTree →₀ ℝ)
    (hb : ∀ᶠ d in atTop, QFBound (semicircleBias d (m d) (f d) 2)
      ((polynomialDegree d : ℝ)^(-(6 : ℝ))))
    (hc : Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (J d),
      polynomialCollisionRadius polynomialDegree d / 2 <
        ‖semicircleCollision (f d) s v - collisionMean d (m d) (f d) s‖}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (J d),
      polynomialCollisionRadius polynomialDegree d < ‖semicircleCollision (f d) s v‖}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hb, polynomialDegree.tendsto_degree.eventually_ge_atTop 2] with d hb hk
  apply measure_mono
  rintro v ⟨s,hs,hr⟩
  refine ⟨s,hs,?_⟩
  let K : ℝ := polynomialDegree d
  have hk2 : 2 ≤ K := by dsimp [K]; exact_mod_cast hk
  have hk0 : 0 < K := by linarith
  have hpow : K^(-(6:ℝ)) ≤ polynomialCollisionRadius polynomialDegree d/2 := by
    change K^(-(6:ℝ)) ≤ K^(-(5:ℝ))/2
    rw [Real.rpow_neg hk0.le, Real.rpow_neg hk0.le, Real.rpow_ofNat, Real.rpow_ofNat]
    rw [←one_div, ←one_div, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hk2 (pow_nonneg hk0.le 5)
  have hmean : ‖collisionMean d (m d) (f d) s‖ ≤ polynomialCollisionRadius polynomialDegree d/2 := by
    by_cases h : s=1
    · rw [h,collisionMean_one]
      apply le_trans _ hpow
      have hnon : 0 ≤ K^(-(6:ℝ)) := Real.rpow_nonneg hk0.le _
      simpa using norm_aeval_le_of_QFBound hb Polynomial.X hnon (fun _ hx => by simpa using abs_le.mpr hx)
    · rw [collisionMean_eq_zero _ _ _ (by have := (Finset.mem_Ico.mp hs).1; omega), norm_zero]
      exact (Real.rpow_nonneg hk0.le _).trans hpow
  have hh := norm_add_le (semicircleCollision (f d) s v - collisionMean d (m d) (f d) s)
    (collisionMean d (m d) (f d) s)
  rw [sub_add_cancel] at hh
  linarith

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `large_deficit` -/

section

/-! # Large dimension deficits in the polynomial-degree collision expansion

A word of total tree cost `R` uses at most `4R` original vertices and
`4R` Wick slots. Two representative maps encode its overlap partitions,
and the slot mate map encodes its Wick pairing. This direct count is useful
when the dimension deficit is comparable to the total cost of the word.
-/

open Filter MeasureTheory Matrix Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical
open Quantitative ProperRecursion CostConstrainedWords

noncomputable local instance {k : ℕ} {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) :
    Fintype (OverlapWickWitness p) := Fintype.ofFinite _

private noncomputable def repMap {α : Type*} (s : Setoid α) (x : α) : α :=
  (Quotient.mk s x).out

private theorem repMap_injective (α : Type*) : Function.Injective (@repMap α) := by
  intro s t h
  have hrel (u : Setoid α) (x y : α) : u.r x y ↔ repMap u x = repMap u y := by
    constructor
    · intro hr
      exact congrArg (fun q : Quotient u => q.out) (Quotient.sound hr)
    · intro hr
      apply Quotient.exact
      exact (Quotient.out_eq _).symm.trans ((congrArg (Quotient.mk u) hr).trans (Quotient.out_eq _))
  exact Setoid.ext fun x y => by rw [hrel s, hrel t, h]

private theorem sum_cost_ge_length {k : ℕ} (ts : Fin k → DerivationTree) :
    k ≤ ∑ i, (ts i).cost := by
  calc
    k = ∑ _i : Fin k, (1:ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => (ts i).cost_pos

private theorem word_diagram_count {k : ℕ} (ts : Fin k → DerivationTree) :
    Nat.card (Σ p : TraceOverlapPattern (Shapes ts), OverlapWickWitness p) ≤
      (4*(∑ i, (ts i).cost)+1)^(8*(∑ i, (ts i).cost)) := by
  let R := ∑ i, (ts i).cost
  let U := SquareOccurrence (Shapes ts)
  let V := CircleOccurrence (Shapes ts)
  let E := FourierSlotOccurrence (Shapes ts)
  let enc (X : Σ p : TraceOverlapPattern (Shapes ts), OverlapWickWitness p) :
      (U → U) × (V → V) × (E → E) :=
    (repMap X.1.square,repMap X.1.circle,fun e => X.2.mate e)
  have hi : Function.Injective enc := by
    rintro ⟨p,w⟩ ⟨q,z⟩ h
    have he := traceOverlapPattern_ext (repMap_injective U (congrArg Prod.fst h))
      (repMap_injective V (congrArg (fun a => a.2.1) h))
    change p = q at he
    subst q
    congr 1
    apply OverlapWickWitness.mate_injective
    exact Equiv.ext (congrFun (congrArg (fun a => a.2.2) h))
  have hu : Nat.card U = R := square_occurrence_card_eq_total_cost ts
  have hv : Nat.card V = 2*R+k := by
    simp only [V, CircleOccurrence, Nat.card_sigma, Nat.card_fin, Shapes, Cactus.encode_circles,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, ←Finset.mul_sum, R]
  have he : Nat.card E = 4*R := original_slot_card_eq_four_total_cost ts
  have hk := sum_cost_ge_length ts
  change k ≤ R at hk
  have hn := Nat.card_le_card_of_injective enc hi
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun, hu, hv, he] at hn
  apply hn.trans
  calc
    _ ≤ (4*R+1)^R * ((4*R+1)^(2*R+k) * (4*R+1)^(4*R)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul
        (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _))
    _ ≤ _ := by rw [←pow_add,←pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

/-- A high-deficit diagram has lost at least two dimensions and its total
cost is at most four times its deficit. -/
def LargeCollisionDeficit {f : DerivationTree →₀ ℝ} {k : ℕ}
    (X : SupportedOriginalWickInput f k) : Prop :=
  2 ≤ dimensionDeficit X.trees X.pattern ∧
  ((∑ i, (X.trees i).cost : ℕ) : ℤ) ≤ 4*dimensionDeficit X.trees X.pattern

/-- Dimension loss pays the complete absolute code count at this word's own
total cost. This includes fixed costs once the dimension is sufficiently large. -/
def PaidCollisionDeficit {f : DerivationTree →₀ ℝ} {k : ℕ} (d : ℕ)
    (X : SupportedOriginalWickInput f k) : Prop :=
  let R := ∑ i, (X.trees i).cost
  let z := dimensionDeficit X.trees X.pattern
  2 ≤ z ∧ (240 + 4*(R:ℝ))^(9*R) ≤ (d:ℝ)^(9*(z:ℝ)/25)

private theorem cost_word_count {R : ℕ} : wordCountEnvelope R ≤ 48^R := by
  have h : 2*R+1 ≤ 3^R := by
    induction R with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      omega
  unfold wordCountEnvelope
  calc
    _ ≤ 3^R * 4^(2*R) := Nat.mul_le_mul_right _ h
    _ = _ := by rw [pow_mul, ←mul_pow]; norm_num

theorem LargeCollisionDeficit.paid {f : DerivationTree →₀ ℝ} {k d M : ℕ}
    {X : SupportedOriginalWickInput f k} (h : LargeCollisionDeficit X)
    (hd : 1 ≤ d) (hm : ∑ i, (X.trees i).cost ≤ M)
    (hroom : (240+4*(M:ℝ))^100 ≤ d) : PaidCollisionDeficit d X := by
  let R := ∑ i, (X.trees i).cost
  let z := dimensionDeficit X.trees X.pattern
  let B := 240+4*(R:ℝ)
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := zero_lt_one.trans_le hd'
  have hB : B ≤ 240+4*(M:ℝ) := by dsimp [B]; linarith only [show (R:ℝ) ≤ M by exact_mod_cast hm]
  have hr := (pow_le_pow_left₀ hB0.le hB 100).trans hroom
  have hc : (R:ℝ) ≤ 4*(z:ℝ) := by exact_mod_cast h.2
  have hbp : B ≤ (d:ℝ)^(1/100:ℝ) := by
    have hh := Real.rpow_le_rpow (pow_nonneg hB0.le 100) hr (by norm_num : (0:ℝ) ≤ 1/100)
    rw [←Real.rpow_natCast, ←Real.rpow_mul hB0.le] at hh
    norm_num at hh
    exact hh
  refine ⟨h.1, ?_⟩
  change B^(9*R) ≤ (d:ℝ)^(9*(z:ℝ)/25)
  apply (pow_le_pow_left₀ hB0.le hbp _).trans
  rw [←Real.rpow_natCast, ←Real.rpow_mul hd0.le]
  apply Real.rpow_le_rpow_of_exponent_le hd'
  push_cast; linarith

private theorem paid_label {k d m : ℕ} (hd : 1 ≤ d) (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1)
    (ts : Fin k → DerivationTree) (p : TraceOverlapPattern (Shapes ts)) (w : OverlapWickWitness p)
    (hdef : 2 ≤ dimensionDeficit ts p) {B : ℝ} (he : B^(9*(∑ i, (ts i).cost)) ≤ (d:ℝ)^(9*(dimensionDeficit ts p:ℝ)/25)) :
    B^(9*(∑ i, (ts i).cost)) * actualWickLabelFactor ts d m p ≤ (d:ℝ)^(-(7/25:ℝ)) := by
  let z := dimensionDeficit ts p
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := zero_lt_one.trans_le hd'
  have hz : (2:ℝ) ≤ z := by exact_mod_cast hdef
  have hab := actualWickLabelFactor_le_actual_aspect (m:=m) ts (by omega : 0< d) p w
  have ha := pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hm (n:=Nat.card (Quotient p.square))
  have hl : actualWickLabelFactor ts d m p ≤ (d:ℝ)*(d:ℝ)^(-(z:ℝ)) :=
    hab.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd0.le ha) (Real.rpow_nonneg hd0.le _))
  calc
    _ ≤ (d:ℝ)^(9*(z:ℝ)/25) * ((d:ℝ)*(d:ℝ)^(-(z:ℝ))) :=
      mul_le_mul he hl (actualWickLabelFactor_nonneg _ _ _ _) (Real.rpow_nonneg hd0.le _)
    _ = (d:ℝ)^(9*(z:ℝ)/25+1-(z:ℝ)) := by
      rw [←mul_assoc, ←Real.rpow_add_one hd0.ne', ←Real.rpow_add hd0]
      congr 1
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd' (by linarith)


/-- Absolute mass of the large-deficit diagrams of one arity, before imposing
the four collision-sector restrictions. Any surviving subfamily satisfies
the same bound. -/
noncomputable def paidCollisionDeficitMass (d m k : ℕ) (f : DerivationTree →₀ ℝ) : ℝ :=
  ∑ X : SupportedOriginalWickInput f k,
    if PaidCollisionDeficit d X then supportedOriginalWickWeight d m X else 0

/-- Direct cost-sensitive bound for the complete large-deficit tail at one
arity. The only coefficient hypothesis is the pointwise growth in tree cost. -/
theorem paidCollisionDeficitMass_le {d m k M : ℕ} (f : DerivationTree →₀ ℝ)
    (hd : 1 ≤ d) (hm : (m:ℝ)/(d:ℝ)^2 ≤ 1)
    (hcost : ∀ w : Fin k → f.support, ∑ i, (w i).val.cost ≤ M)
    (hc : ∀ t ∈ f.support, |f t| ≤ 5^t.cost) :
    paidCollisionDeficitMass d m k f ≤ (M+1:ℕ)*(d:ℝ)^(-(7/25:ℝ)) := by
  classical
  let T := fun w : Fin k → f.support => ∑ i, (w i).val.cost
  let F := fun w : Fin k → f.support =>
    ∑ Y : PatternWickWitness (Shapes (fun i => (w i).val)),
      if PaidCollisionDeficit d (Sigma.mk w Y) then supportedOriginalWickWeight d m (Sigma.mk w Y) else 0
  have he : paidCollisionDeficitMass d m k f = ∑ w, F w := by
    unfold paidCollisionDeficitMass
    rw [Fintype.sum_sigma]
  rw [he, ←Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.range (M+1)) (g:=T)
    (fun w _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hcost w))) F]
  calc
    _ ≤ ∑ _r ∈ Finset.range (M+1), (d:ℝ)^(-(7/25:ℝ)) := by
      apply Finset.sum_le_sum
      intro r hr
      let B := 240+4*(r:ℝ)
      have hBp : 0 < B := by dsimp [B]; positivity
      let U := Finset.univ.filter (fun w : Fin k → f.support => T w = r)
      let x := (d:ℝ)^(-(7/25:ℝ))
      have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hbc : (4*(r:ℝ)+1) ≤ B := by
        dsimp [B]; linarith
      have hn : U.card ≤ 48^r := by
        apply le_trans _ cost_word_count
        exact family_card_le_of_total_cost U (fun w i => (w i).val)
          (fun w z h => funext fun i => Subtype.ext (congrFun h i)) r
          (fun w hw => (Finset.mem_filter.mp hw).2.le)
      have hW (w : Fin k → f.support) (hw : w∈U) : F w ≤ B^(8*r)*5^r * (x/B^(9*r)) := by
        let ts := fun i => (w i).val
        have hT : ∑ i, (ts i).cost = r := (Finset.mem_filter.mp hw).2
        have hN := word_diagram_count ts
        rw [hT] at hN
        have hN' : (Nat.card (PatternWickWitness (Shapes ts)):ℝ) ≤ B^(8*r) := by
          apply le_trans (by exact_mod_cast hN : (Nat.card (PatternWickWitness (Shapes ts)):ℝ) ≤ ((4*r+1:ℕ):ℝ)^(8*r))
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by simpa using hbc) _
        have hcoeff : (∏ i, |f (ts i)|) ≤ (5:ℝ)^r := by
          calc
            _ ≤ ∏ i, (5:ℝ)^(ts i).cost := Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hc _ (w i).property)
            _ = _ := by rw [Finset.prod_pow_eq_pow_sum,hT]
        calc
          F w ≤ ∑ _Y : PatternWickWitness (Shapes ts), (5:ℝ)^r*(x/B^(9*r)) := by
            apply Finset.sum_le_sum
            intro Y _
            split_ifs with hy
            · have hpay := hy.2
              change (240+4*((∑ i,(ts i).cost : ℕ):ℝ))^(9*∑ i,(ts i).cost) ≤ _ at hpay
              rw [hT] at hpay
              have hb := paid_label hd hm ts Y.1 Y.2 hy.1 (B:=B) (by rw [hT]; exact hpay)
              rw [hT] at hb
              change (∏ i, |f (ts i)|)*actualWickLabelFactor ts d m Y.1 ≤ _
              apply mul_le_mul hcoeff ((le_div_iff₀ (pow_pos hBp _)).mpr _) (actualWickLabelFactor_nonneg _ _ _ _) (by positivity)
              linarith only [hb]
            · positivity
          _ ≤ _ := by
            rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
            exact (mul_le_mul_of_nonneg_right hN' (by positivity)).trans_eq (by ring)
      calc
        _ ≤ ∑ _w ∈ U, B^(8*r)*5^r * (x/B^(9*r)) := Finset.sum_le_sum hW
        _ ≤ (48:ℝ)^r * (B^(8*r)*5^r * (x/B^(9*r))) := by
          rw [Finset.sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
        _ ≤ x := by
          have h240 : (240:ℝ) ≤ B := by dsimp [B]; linarith only [Nat.cast_nonneg (α:=ℝ) r]
          have ht : (48:ℝ)^r*5^r ≤ B^r := by rw [←mul_pow,show (48:ℝ)*5=240 by norm_num]; exact pow_le_pow_left₀ (by norm_num) h240 _
          have hb : (48:ℝ)^r*(B^(8*r)*5^r) ≤ B^(9*r) := by
            convert mul_le_mul_of_nonneg_right ht (pow_nonneg hBp.le (8*r)) using 1
            · ring
            · rw [←pow_add]; congr 1; omega
          calc
            _ = ((48:ℝ)^r*(B^(8*r)*5^r))*(x/B^(9*r)) := by ring
            _ ≤ B^(9*r)*(x/B^(9*r)) := mul_le_mul_of_nonneg_right hb (by positivity)
            _ = x := by field_simp
    _ = _ := by simp

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
