import graph.polynomial.horizontal.direct
import roadmap.critical_window_construction

/-!
# Critical backtrack low

This module collects the following parts, each in its own section:

- `collision_moment_floor`: A lower bound on a high trace moment at the first horizontal level
- `critical_backtrack_low`: Centering the finite backtrack coefficient in the cost of its tail
-/

/-! ## `collision_moment_floor` -/

section

/-! # A lower bound on a high trace moment at the first horizontal level

Squaring twice propagates the known fourth-moment lower bound to order sixteen.
Each squaring costs one factor of the dimension by Cauchy–Schwarz on the trace.
-/

open Matrix MeasureTheory Filter Topology
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof HorizontalJoin

private theorem trace_moment_double {d m : ℕ} (B : (Fin m → Fin d → ℝ) → Mat d)
    (hs : ∀ v, (B v).IsSymm) (hpoly : ∀ i j, IsPolyFn (fun v => B v i j)) (k : ℕ) :
    (∫ v, ((B v)^k).trace ∂gaussianSample d m)^2 ≤
      d * ∫ v, ((B v)^(k*2)).trace ∂gaussianSample d m := by
  let μ := gaussianSample d m
  let x := fun v => ((B v)^k).trace
  let a := ∫ v, x v ∂μ
  have hx : Integrable x μ := (IsPolyFn.trace_pow hpoly k).integrable
  have h2 := (IsPolyFn.trace_pow hpoly (k*2)).integrable
  have hpt (v) : (x v)^2 ≤ d * ((B v)^(k*2)).trace := by
    have h := CompressedLiftGram.frobInner_sq_le_self_mul_self (1 : Mat d) ((B v)^k)
    rw [frobInner_one_left, frobInner_one_one, frobInner, ((hs v).pow k).eq, ← pow_two, ← pow_mul] at h
    exact h
  have h := integral_mono ((hx.const_mul (2*a)).sub (integrable_const (a^2))) (h2.const_mul (d:ℝ))
    (fun v => (show 2*a*x v-a^2 ≤ x v^2 by nlinarith only [sq_nonneg (x v-a)]).trans (hpt v))
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hx.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, integral_const_mul] at h
  change 2*a*a-a^2 ≤ _ at h
  change a^2 ≤ _
  linarith

/-- The first random collision has sixteenth trace moment at least
`1 / (16^4 d^7)` whenever the normalized finite covariance is at least one half. -/
theorem first_collision_sixteenth_floor {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m)
    (f : DerivationTree →₀ ℝ) (hc : 1/2 ≤ normTerminalCoefficient (aspect d m) f d m) :
    1 / (16^4 * (d:ℝ)^7) ≤
      ∫ v : Fin m → Fin d → ℝ, ((randomCollisionPart f 1 v *
        (randomCollisionPart f 1 v).transpose)^8).trace ∂gaussianSample d m := by
  let A := fun v : Fin m → Fin d → ℝ => randomCollisionPart f 1 v
  let B := fun v => A v * (A v).transpose
  let M := fun k : ℕ => ∫ v, ((B v)^k).trace ∂gaussianSample d m
  have hp (i j : Fin d) : IsPolyFn (fun v => A v i j) := by
    have h₁ := ActualMixedCollision.randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=0) f false i j
    have h₂ := ActualMixedCollision.randomCollisionLevel_isPolyFn (d:=d) (m:=m) (n:=0) f true i j
    simpa only [A, randomCollisionPart, Matrix.add_apply, ActualMixedCollision.randomCollisionLevel,
      Bool.false_eq_true, ite_false, ite_true] using h₁.add h₂
  have hdouble (k : ℕ) : (M k)^2 ≤ d * M (k*2) := by
    apply trace_moment_double B (fun v => by simp [B, Matrix.IsSymm, Matrix.transpose_mul])
    intro i j
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply]
    exact IsPolyFn.sum _ (fun t _ => (hp i t).mul (hp j t))
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0:ℝ) < d := by linarith
  have hc2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hc 2
  have hh : 1/(4*(d:ℝ)) ≤ 2*(normTerminalCoefficient (aspect d m) f d m)^2/((d:ℝ)+2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hc2 hdp.le,hd2]
  have hl : 1/(16*(d:ℝ)) ≤ M 2 := calc
    _ = d*(1/(4*(d:ℝ)))^2 := by field_simp; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) hdp.le).trans
      (ColumnCollision.first_trace_fourth_lower (by omega) hm f)
  have hm4 : 1/(16^2*(d:ℝ)^3) ≤ M 4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := (pow_le_pow_left₀ (by positivity) hl 2).trans (hdouble 2)
    change _ ≤ (d:ℝ)*M 4 at h
    field_simp at h
    linarith only [h]
  have hm8 := (pow_le_pow_left₀ (by positivity) hm4 2).trans (hdouble 4)
  change _ ≤ (d:ℝ)*M 8 at hm8
  change _ ≤ M 8
  apply (div_le_iff₀ (by positivity)).mpr
  field_simp at hm8
  linarith only [hm8]

/-- For the calibrated primal witness at `ε = 1/8`, the variance and the finite-label
loss give the covariance hypothesis of the sixteenth-moment floor. -/
theorem primal_witness_sixteenth_floor :
    let ε := (1 / 8 : ℝ)
    let P := witness (ε := ε) (by norm_num) (by norm_num)
    ∀ᶠ d : ℕ in atTop, 1 / (16^4 * (d:ℝ)^7) ≤
      ∫ v : Fin (P.sampleMinus d) → Fin d → ℝ,
        let A := randomCollisionPart (retainedWith ε P.primalCoefficients P.size d) 1 v
        ((A * A.transpose)^8).trace ∂gaussianSample d (P.sampleMinus d) := by
  intro ε P
  have hε : 0 < ε := by norm_num [ε]
  have hε' : ε < 1/2 := by norm_num [ε]
  let C := 3 * (witnessCutoff + 1) + 1
  have hC : 0 < C := by dsimp [C]; linarith only [witnessCutoff_pos]
  have hK := pow_div_dimension hε' 2 (t := 1) (by norm_num [ε, exponent])
  have hr := hK.tendsto_zero_of_tendsto (quadraticDegree.slack_tendsto (degree_tendsto hε'))
  have ha : AdmissibleFamily 0 1 P.sampleMinus (fun d => aspect d (P.sampleMinus d)) :=
    P.endpointPrimalAdmissible
  filter_upwards [witness_primal_variance hε hε' (by norm_num [ε]),
    polynomialWitness.feedback_dimensions ha, eventually_ge_atTop (8:ℕ),
    (degree_tendsto hε').eventually_ge_atTop 1,
    hr.eventually_le_const (by positivity : 0 < 1/(8*C^2))] with d hv hm hd hk hr
  let f := retainedWith ε P.primalCoefficients P.size d
  let m := P.sampleMinus d
  let V := 3 * P.size d + 1
  have hdR : (8:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have hm' : (d:ℝ) ≤ m := by
    have h := hm.1
    change (d:ℝ)^2/8 ≤ (m:ℝ) at h
    nlinarith only [h, mul_le_mul_of_nonneg_right hdR hd0.le]
  have hvar : 1-1/(d:ℝ) ≤ leadingVariance (aspect d m) f ∧ leadingVariance (aspect d m) f ≤ 1 := hv
  have hratio : (m:ℝ)/(d:ℝ)^2 = aspect d m/2 := by unfold aspect; ring
  have hsize : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ V := by
    intro t ht
    rw [Cactus.encode_vertexCount]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (retained_support_cost _ _ _ _ t ht)) _
  have hone : 1/(d:ℝ) ≤ 1/8 := by gcongr
  have hb := semicircleBias_two_QFBound_of_variance f (by omega : 0 < d) hm.2.2 hratio hsize
    (by linarith only [hvar.1,hone]) hvar.1 hvar.2
  have hV : (V:ℝ) ≤ C*(degree ε d : ℝ) := by
    dsimp [V,C]; push_cast
    have hh := witness_size_le hε hε' d
    change (P.size d : ℝ) ≤ _ at hh
    have hkR : (1:ℝ) ≤ degree ε d := by exact_mod_cast hk
    linarith
  have hV2 : (V:ℝ)^2/(d:ℝ) ≤ 1/8 := by
    simp only [Real.rpow_one] at hr
    calc
      _ ≤ (C * (degree ε d : ℝ))^2 / d := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hV 2) hd0.le
      _ = C^2 * ((degree ε d : ℝ)^2 / d) := by ring
      _ ≤ C^2 * (1/(8*C^2)) := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
      _ = 1/8 := by field_simp [hC.ne']
  have hVM := div_le_div_of_nonneg_left (sq_nonneg (V:ℝ)) hd0 hm'
  rw [semicircleBias_two_eq_second_trace f (by omega),
    ← normTerminalCoefficient_eq_second_trace (by omega) hm.2.2 hratio] at hb
  let i : Fin d := ⟨0,by omega⟩
  have he := hb.2 (Pi.single i 1)
  have hc : |normTerminalCoefficient (aspect d m) f d m - 1| ≤
      1/(d:ℝ) + ((V:ℝ)^2/d + (V:ℝ)^2/m) := by
    simpa [Matrix.smul_mulVec, Pi.single_apply, Matrix.mulVec_single, dotProduct, i] using he
  exact first_collision_sixteenth_floor (by omega) hm.2.2 f
    (by linarith only [(abs_le.mp hc).1,hone,hV2,hVM])

/-- For every fixed logarithmic prefactor, the proposed B1 right-hand side with
`ε=1/8`, `p=4` is eventually strictly below the actual first-level moment. -/
theorem primal_witness_exceeds_collision_budget (B : ℝ) :
    let ε := (1 / 8 : ℝ)
    let P := witness (ε := ε) (by norm_num) (by norm_num)
    ∀ᶠ d : ℕ in atTop,
      2 * (d : ℝ) ^ (-(1 / 4 : ℝ)) *
          (B * Real.log d ^ B * ((degree ε d : ℕ) : ℝ) ^ (-(4 + 12 * ε))) ^ 12 <
        ∫ v : Fin (P.sampleMinus d) → Fin d → ℝ,
          let A := randomCollisionPart (retainedWith ε P.primalCoefficients P.size d) 1 v
          ((A * A.transpose)^8).trace ∂gaussianSample d (P.sampleMinus d) := by
  intro ε P
  have hlog := ((isLittleO_log_rpow_rpow_atTop B (by norm_num : (0:ℝ)<1/16)).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (show 0 < (|B| + 1)⁻¹ by positivity)
  have hbig := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [primal_witness_sixteenth_floor, hlog, eventually_ge_atTop (1:ℕ),
    hbig.eventually_gt_atTop (2*16^4)] with d hfloor hlog hd hbig
  apply lt_of_lt_of_le _ hfloor
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := lt_of_lt_of_le zero_lt_one hd1
  have hk := (degree_bounds (ε := ε) (by norm_num [ε]) hd).1
  have he : exponent ε = 1/8 := by norm_num [ε, exponent]
  rw [he] at hk
  have hkp : (0:ℝ) < degree ε d := (Real.rpow_pos_of_pos hd0 _).trans_le hk
  have hn := Real.rpow_nonneg (Real.log_nonneg hd1) B
  simp only [Function.comp_apply, Real.norm_of_nonneg hn, Real.norm_of_nonneg
    (Real.rpow_nonneg hd0.le _)] at hlog
  have hpref : |B| * Real.log d ^ B ≤ (d:ℝ)^(1/16:ℝ) := by
    calc _ ≤ (|B|+1) * ((|B|+1)⁻¹ * (d:ℝ)^(1/16:ℝ)) := mul_le_mul
          (by linarith) hlog hn (by positivity)
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hdec : ((degree ε d : ℕ):ℝ)^(-(4+12*ε)) ≤ (d:ℝ)^(-(11/16:ℝ)) := by
    have ht := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hd0 _) hk
      (show -(4+12*ε) ≤ 0 by norm_num [ε])
    refine ht.trans_eq ?_
    rw [← Real.rpow_mul hd0.le]
    congr 1
    norm_num [ε]
  have hterm : |B * Real.log d ^ B * ((degree ε d : ℕ):ℝ)^(-(4+12*ε))| ≤
      (d:ℝ)^(-(5/8:ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg (Real.rpow_nonneg hkp.le _)]
    exact (mul_le_mul hpref hdec (Real.rpow_nonneg hkp.le _) (Real.rpow_nonneg hd0.le _)).trans_eq
      (by rw [← Real.rpow_add hd0]; norm_num)
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hterm 12
  rw [Even.pow_abs (by decide : Even 12)] at hpow
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (by positivity))
  rw [← Real.rpow_natCast ((d:ℝ)^(-(5/8:ℝ))) 12, ← Real.rpow_mul hd0.le, mul_assoc, ← Real.rpow_add hd0]
  apply (lt_div_iff₀ (by positivity)).mpr
  have hexp : (d:ℝ)^(-(1/4:ℝ) + -(5/8:ℝ) * (12:ℕ)) * (d:ℝ)^7 =
      ((d:ℝ)^(3/4:ℝ))⁻¹ := by
    rw [← Real.rpow_natCast (d:ℝ) 7, ← Real.rpow_add hd0, ← Real.rpow_neg hd0.le]
    congr 1; norm_num
  change 2*16^4 < (d:ℝ)^(3/4:ℝ) at hbig
  have hh := (div_lt_one (Real.rpow_pos_of_pos hd0 (3/4:ℝ))).mpr hbig
  rw [div_eq_mul_inv, ← hexp] at hh
  linarith only [hh]

/-- The original uniform moment budget fails even for the calibrated primal family. -/
theorem primal_collisionMomentBudget_false :
    let ε := (1/8 : ℝ)
    let P := witness (ε := ε) (by norm_num) (by norm_num)
    ¬ CollisionMomentBudget ε P.sampleMinus P.size P.primalCoefficients := by
  intro ε P h
  obtain ⟨B, hB⟩ := h 4 (by decide)
  obtain ⟨d, hlt, hle⟩ := ((primal_witness_exceeds_collision_budget B).and hB).exists
  have hmem : 1 ∈ Finset.Ico 1 (levels ε d) := by
    refine Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩
    exact lt_of_lt_of_le (by omega) (polynomialEscapeLength_ge (degree ε) d)
  exact (not_lt_of_ge (hle 1 hmem)) hlt

end EllipsoidFitting.Roadmap

end

/-! ## `critical_backtrack_low` -/

section

/-! # Centering the finite backtrack coefficient in the cost of its tail

The finite extension ratio is Lipschitz in the number of occupied labels.
The squared retained coefficients give a product measure on a horizontal
word. Centering its total cost removes all cross terms between children.
-/

open Matrix MeasureTheory Filter
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.Backtrack
open EllipsoidFitting.Graph Graph.HorizontalJoin Graph.ProperRecursion Quantitative
  Graph.OriginalEstimatesProof Graph.BipartiteShape

private theorem extension_step {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    |finiteExtensionRatio n a b - finiteExtensionRatio n (a+1) b| ≤ (b:ℝ)/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  by_cases ha : a < n
  · let k := n-(a+1)
    have hk : n-a=k+1 := by dsimp [k]; omega
    cases b with
    | zero => simp [finiteExtensionRatio]
    | succ b =>
      have hc : (k+1).descFactorial (b+1) =
          k.descFactorial (b+1)+(b+1)*k.descFactorial b := by
        rw [Nat.succ_descFactorial_succ]
        have h := Nat.descFactorial_mul_self k b
        nlinarith
      have hp : (k.descFactorial b : ℝ) ≤ (n:ℝ)^b := by
        exact_mod_cast (Nat.descFactorial_le_pow k b).trans (Nat.pow_le_pow_left (by dsimp [k]; omega) b)
      simp only [finiteExtensionRatio,hk,← show n-(a+1)=k from rfl,←sub_div]
      change |(((k+1).descFactorial (b+1):ℝ) - (k.descFactorial (b+1):ℝ)) / (n:ℝ)^(b+1)| ≤ _
      rw [hc]
      push_cast
      rw [show (k.descFactorial (b+1):ℝ) + ((b:ℝ)+1)*k.descFactorial b - k.descFactorial (b+1)
          = ((b:ℝ)+1)*k.descFactorial b by ring,abs_of_nonneg (by positivity),pow_succ]
      rw [div_le_div_iff₀ (by positivity) hn']
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
        (by positivity : 0≤(b:ℝ)+1)) hn'.le]
  · simp only [finiteExtensionRatio,Nat.sub_eq_zero_of_le (by omega : n ≤ a),
      Nat.sub_eq_zero_of_le (by omega : n ≤ a+1),sub_self,abs_zero]
    positivity

private theorem steps_bound (F : ℕ → ℝ) {L : ℝ} (step : ∀ k, |F k-F (k+1)|≤ L)
    (a b : ℕ) : |F a-F b| ≤ L*|(a:ℝ)-b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm,abs_sub_comm (a:ℝ)]
    exact this b a (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have he := abs_sub_le (F a) (F (a+k)) (F (a+k+1))
    have hh := (ih (by omega)).trans_eq (by
      rw [Nat.cast_add,show (a:ℝ)-(a+k) = -(k:ℝ) by ring,abs_neg,abs_of_nonneg (Nat.cast_nonneg k)] : _=L*(k:ℝ))
    have := add_le_add hh (step (a+k))
    push_cast
    rw [show (a:ℝ)-(a+((k:ℝ)+1)) = -((k:ℝ)+1) by ring,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1)]
    exact (he.trans this).trans_eq (by ring)

private noncomputable def extensionAt (γ : ℝ) (f : DerivationTree →₀ ℝ) (d m k : ℕ) : ℝ :=
  weightedCovariance γ f (fun C =>
    finiteExtensionRatio m k (graphClassCost C) *
    finiteExtensionRatio d (2*k+1) (2*graphClassCost C))

private theorem extensionAt_lipschitz {d m : ℕ} (hd : 0< d) (hdm : d ≤ m) {γ : ℝ} (hg : 0≤γ)
    (b : ℕ → ℝ) (L D S : ℕ) (hb : b 1=0) (k l : ℕ) :
    let f := retained b L D S
    |extensionAt γ f d m k - extensionAt γ f d m l| ≤
      (5*FiniteForcing.costMoment γ f/d)*|(k:ℝ)-l| := by
  intro f
  have hm := hd.trans_le hdm
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let E := fun a (t : DerivationTree) => finiteExtensionRatio m a t.cost *
    finiteExtensionRatio d (2*a+1) (2*t.cost)
  let q := fun t : DerivationTree => γ^t.cost*(f t)^2
  have hq t : 0≤ q t := by dsimp [q]; positivity
  have he a : extensionAt γ f d m a = ∑ t ∈ f.support, q t*E a t :=
    retained_covariance γ b L D S hb _
  have hab (t : DerivationTree) : |E k t-E l t| ≤ (5*(t.cost:ℝ)/d)*|(k:ℝ)-l| := by
    let x := fun a => finiteExtensionRatio m a t.cost
    let y := fun a => finiteExtensionRatio d (2*a+1) (2*t.cost)
    have hx := steps_bound (fun a => finiteExtensionRatio m a t.cost) (fun a => extension_step hm a _) k l
    have hy := steps_bound (fun a => finiteExtensionRatio d a (2*t.cost)) (fun a => extension_step hd a _) (2*k+1) (2*l+1)
    have hx' : |x k-x l| ≤ ((t.cost:ℝ)/d)*|(k:ℝ)-l| :=
      hx.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd' (by exact_mod_cast hdm)) (abs_nonneg _))
    have hy' : |y k-y l| ≤ (4*(t.cost:ℝ)/d)*|(k:ℝ)-l| := by
      apply hy.trans_eq
      push_cast
      rw [show 2*(k:ℝ)+1-(2*l+1)=2*((k:ℝ)-l) by ring, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      ring
    change |x k*y k-x l*y l| ≤ _
    rw [show x k*y k-x l*y l=(x k-x l)*y k+x l*(y k-y l) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (finiteExtensionRatio_nonneg d _ _),
      abs_of_nonneg (finiteExtensionRatio_nonneg m _ _)]
    have hxy := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (finiteExtensionRatio_le_one hd (2*k+1) (2*t.cost))).trans hx')
      ((mul_le_of_le_one_left (abs_nonneg _) (finiteExtensionRatio_le_one hm l t.cost)).trans hy')
    exact hxy.trans_eq (by ring)
  simp only [he,←Finset.sum_sub_distrib,←mul_sub]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ t ∈ f.support, (q t*(t.cost:ℝ)^2)*(5/d*|(k:ℝ)-l|) := by
          apply Finset.sum_le_sum
          intro t _
          rw [abs_mul,abs_of_nonneg (hq t)]
          have hcost : (1:ℝ)≤ t.cost := by exact_mod_cast t.cost_pos
          have hcs : (t.cost:ℝ) ≤ (t.cost:ℝ)^2 := by nlinarith
          apply (mul_le_mul_of_nonneg_left (hab t) (hq t)).trans
          have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs (hq t))
            (by positivity : 0 ≤ 5/(d:ℝ)*|(k:ℝ)-l|)
          exact (by ring : q t*(5*(t.cost:ℝ)/d*|(k:ℝ)-l|) = q t*(t.cost:ℝ)*(5/d*|(k:ℝ)-l|)) ▸ hh
       _ = _ := by rw [←Finset.sum_mul]; unfold FiniteForcing.costMoment; dsimp only [q]; ring

/-- For independent child costs of a subprobability law, the squared centered
word cost charges only one copy of the child variance per position. -/
private theorem word_centered_energy {α : Type*} [Fintype α] (j : ℕ) (q z : α → ℝ)
    (hq : ∀ t, 0 ≤ q t) (hm : ∑ t, q t ≤ 1) (hz : ∑ t, q t*z t = 0) :
    ∑ w : Fin j → α, (∏ i, q (w i))*(∑ i, z (w i))^2 ≤
      (j:ℝ)* ∑ t, q t*(z t)^2 := by
  classical
  let W := Fin j → α
  let P (w : W) := ∏ i, q (w i)
  let g (i : Fin j) (k : Fin j) (t : α) := if k=i then z t else 1
  have hprod (i : Fin j) (w : W) : (∏ k, g i k (w k)) = z (w i) := by simp [g]
  have hpair (i l : Fin j) :
      (∑ w : W, P w * z (w i) * z (w l)) = ∏ k, ∑ t, q t*g i k t*g l k t := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp only [Finset.prod_mul_distrib,hprod,P]
  have hdiag (i : Fin j) :
      ∏ k, ∑ t, q t*g i k t*g i k t ≤ ∑ t, q t*(z t)^2 := by
    rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [g,ite_true,mul_assoc,←sq]
    apply mul_le_of_le_one_right (Finset.sum_nonneg fun t _ => mul_nonneg (hq t) (sq_nonneg _))
    apply Finset.prod_le_one₀
    · intro k hk
      simp only [ite_eq_right (Finset.ne_of_mem_erase hk),one_pow,mul_one]
      exact Finset.sum_nonneg fun t _ => hq t
    · intro k hk
      simpa only [ite_eq_right (Finset.ne_of_mem_erase hk),one_pow,mul_one] using hm
  have hbound (i l : Fin j) : (∑ w : W, P w*z (w i)*z (w l)) ≤
      if l=i then ∑ t, q t*(z t)^2 else 0 := by
    rw [hpair]
    by_cases hil : l=i
    · subst l; simpa using hdiag i
    · rw [ite_eq_right hil]
      exact le_of_eq (Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [g,Ne.symm hil] using hz))
  calc _ = ∑ w : W, ∑ i, ∑ l, P w*z (w i)*z (w l) := by
          apply Finset.sum_congr rfl
          intro w _
          change P w* (∑ i, z (w i))^2 = _
          simp only [pow_two,Finset.sum_mul,Finset.mul_sum,mul_assoc]
          exact Finset.sum_comm
       _ = ∑ i, ∑ l, ∑ w : W, P w*z (w i)*z (w l) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
       _ ≤ ∑ i : Fin j, ∑ l : Fin j, if l=i then ∑ t, q t*(z t)^2 else 0 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hbound i l
       _ = _ := by simp

private theorem word_rounded_center {α : Type*} [Fintype α] (j : ℕ) (q : α → ℝ) (c : α → ℕ)
    (hq : ∀ t, 0≤ q t) (hm0 : 0<∑ t, q t) (hm : ∑ t, q t ≤ 1) :
    let μ := (∑ t, q t*(c t:ℝ))/(∑ t, q t)
    let k := ⌊(j:ℝ)*μ⌋₊
    ∑ w : Fin j → α, (∏ i, q (w i))*(((∑ i, c (w i):ℕ):ℝ)-k)^2 ≤
      2*((j:ℝ)* ∑ t, q t*(c t:ℝ)^2+1) := by
  intro μ k
  have hmean : μ*(∑ t, q t)=∑ t, q t*(c t:ℝ) := div_mul_cancel₀ _ hm0.ne'
  let z t := (c t:ℝ)-μ
  have hz : ∑ t, q t*z t=0 := by simp only [z,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]; linarith only [hmean]
  have hvar : ∑ t, q t*(z t)^2 ≤ ∑ t, q t*(c t:ℝ)^2 := by
    have hsplit (t) : q t*z t^2 = q t*(c t:ℝ)^2-2*μ*(q t*(c t:ℝ))+μ^2*q t := by dsimp [z]; ring
    simp only [hsplit,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
    nlinarith only [mul_nonneg (sq_nonneg μ) hm0.le,congrArg (μ * ·) hmean]
  have hμ : 0≤μ := div_nonneg (Finset.sum_nonneg (fun t _ => mul_nonneg (hq t) (Nat.cast_nonneg _))) hm0.le
  have hlo : 0 ≤ (j:ℝ)*μ-k := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hhi : (j:ℝ)*μ-k ≤ 1 := by linarith only [Nat.lt_floor_add_one ((j:ℝ)*μ)]
  have hmass : (∑ w : Fin j → α, ∏ i, q (w i)) ≤ 1 := by
    rw [←Fintype.prod_sum]
    exact Finset.prod_le_one₀ (fun i _ => hm0.le) (fun i _ => hm)
  have he := (word_centered_energy j q z hq hm hz).trans (mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg _))
  calc _ ≤ ∑ w : Fin j → α, (∏ i, q (w i)) * (2*((∑ i,z (w i))^2+1)) := by
          apply Finset.sum_le_sum
          intro w _
          apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun i _ => hq _)
          have hid : ((∑ i, c (w i):ℕ):ℝ)-k = (∑ i, z (w i))+((j:ℝ)*μ-k) := by
            simp [z,Finset.sum_sub_distrib]
          rw [hid]
          nlinarith only [sq_nonneg ((∑ i, z (w i))-((j:ℝ)*μ-k)),mul_self_le_mul_self hlo hhi]
       _ = 2*((∑ w : Fin j → α,(∏ i,q (w i))*(∑ i,z (w i))^2)+∑ w : Fin j → α, ∏ i,q (w i)) := by
          simp only [Finset.mul_sum,←Finset.sum_add_distrib,mul_add]
          exact Finset.sum_congr rfl fun w _ => by ring
       _ ≤ _ := by linarith

private theorem residual_frob_le {d m : ℕ} (hd : 0< d) (hm : 0 < m) {γ : ℝ} (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (hf : ∀ t ∈ f.support, Cactus.Proper t) {j : ℕ} (hj : 0< j) (k : ℕ) :
    let cost (a : Fin j → f.support) := ∑ i, (a i).val.cost
    let β := extensionAt γ f d m k-1
    let X (v : Fin m → Fin d → ℝ) := backtrackNormCorrection f (j+1) v - β • horizontalRecurrenceLevel f j v
    let coeff (a : Fin j → f.support) := (∏ i, f (a i).val)*(extensionAt γ f d m (cost a)-extensionAt γ f d m k)
    (∫ v, frobInner (X v) (X v) ∂gaussianSample d m) ≤
      (∑ a, (coeff a)^2*(2*γ^(cost a)))*(d:ℝ) := by
  intro cost β X coeff
  let W := Fin j → f.support
  let frame (a : W) := FramedShape.chain (List.ofFn fun i => Cactus.encode (a i).val)
  have hX (v) : X v = ∑ a : W, coeff a • (frame a).toShape.matrix v := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    dsimp only [X]
    rw [backtrackNormCorrection_firstTail hd hm hcal, horizontalRecurrenceLevel_pos f hj,
      evaluate_horizontal_tuple,Finset.smul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    obtain ⟨_,_,_,ht,hc⟩ := TerminalChain.word_fourier_geometry hj a
    change (frame a).toShape.squares = cost a at ht
    change (frame a).toShape.circles = 2*cost a+1 at hc
    have hw : normTailCoefficient γ f (frame a) d m = extensionAt γ f d m (cost a) := by
      unfold normTailCoefficient classBacktrackRatio extensionAt
      rw [ht,hc]
    rw [smul_smul,←sub_smul]
    congr 1
    change (∏ i, f (a i).val)*(normTailCoefficient γ f (frame a) d m-1)-β*(∏ i, f (a i).val)=coeff a
    rw [hw]
    dsimp only [β,coeff]
    ring
  have hpoly (i l : Fin d) : IsPolyFn (fun v => X v i l) := by
    simp only [hX,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact IsPolyFn.sum _ fun a _ => ((frame a).toShape.matrix_isPolyFn i l).smul _
  have he : (∫ v, frobInner (X v) (X v) ∂gaussianSample d m) =
      ∑ i, ∑ l, ∫ v, (X v i l)^2 ∂gaussianSample d m := by
    simp only [frobInner_eq_sum,←sq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun l _ => ((hpoly i l).pow 2).integrable)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun l _ => ((hpoly i l).pow 2).integrable
  rw [he]
  simp_rw [hX,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact (div_le_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ))).mp
    (TerminalChain.arbitrary_word_second_moment hd hg hcal.le f hf hj coeff)

private theorem centered_coefficient_sq {γ A : ℝ} (hg : 0≤γ)
    (f : DerivationTree →₀ ℝ) {j : ℕ} (a : Fin j → f.support)
    {u z : ℝ} (h : |u| ≤ A*|z|) :
    ((∏ i, f (a i).val)*u)^2*(2*γ^(∑ i, (a i).val.cost)) ≤
      2*A^2*((∏ i, γ^(a i).val.cost*(f (a i).val)^2)*z^2) := by
  have hw := pow_le_pow_left₀ (abs_nonneg _) h 2
  simp only [mul_pow,sq_abs] at hw
  have hp := mul_nonneg (sq_nonneg (∏ i, f (a i).val))
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (pow_nonneg hg (∑ i, (a i).val.cost)))
  simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow,mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hw hp]

private theorem centered_constant {V M d : ℝ} (hd : 0 < d) (hv : 0 ≤ V) (hM : V ≤ M) (j : ℕ) :
    (2*(5*V/d)^2*(2*((j:ℝ)*V+1)))*d ≤ 100*M^2*((j:ℝ)*M+1)/d := by
  calc _ = 100*V^2*((j:ℝ)*V+1)/d := by field_simp; ring
       _ ≤ _ := by gcongr

/-- Subtracting the finite coefficient at the rounded mean word cost removes
the quadratic-in-length part of the backtrack energy. The scalar and residual
bounds hold for the same deterministic centering at every positive arity. -/
theorem centered_level_energy {d m : ℕ} (hd : 0< d) (hdm : d ≤ m) {γ : ℝ} (hg : 0≤γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (b : ℕ → ℝ) (L D S : ℕ) (hb : b 1=0)
    {M : ℝ} {j : ℕ} (hj : 0< j) :
    let f := retained b L D S
    1/2 ≤ leadingVariance γ f → 1-1/(d:ℝ) ≤ leadingVariance γ f →
    leadingVariance γ f ≤ 1 → FiniteForcing.costMoment γ f ≤ M →
    ∃ β : ℝ, |β| ≤ (1+(10*(j:ℝ)*M+7)*M)/d ∧
      (∫ v : Fin m → Fin d → ℝ,
        let X := backtrackNormCorrection f (j+1) v - β • horizontalRecurrenceLevel f j v
        frobInner X X ∂gaussianSample d m) ≤ 100*M^2*((j:ℝ)*M+1)/d := by
  intro f hv0 hv hu hM
  let q (t : f.support) := γ^t.val.cost*(f t.val)^2
  let c (t : f.support) := t.val.cost
  let μ := (∑ t, q t*(c t:ℝ))/(∑ t, q t)
  let k := ⌊(j:ℝ)*μ⌋₊
  let β := extensionAt γ f d m k - 1
  let V := FiniteForcing.costMoment γ f
  let A := 5*V/d
  have hq t : 0≤ q t := by dsimp [q]; positivity
  have hmass : ∑ t, q t = leadingVariance γ f := by
    rw [retained_leadingVariance_eq b L D S hb γ]
    exact Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2)
  have hmass0 : 0 < ∑ t, q t := by rw [hmass]; linarith only [hv0]
  have hmom : ∑ t, q t*(c t:ℝ)^2 = V :=
    Finset.sum_coe_sort f.support (fun t => γ^t.cost*(f t)^2*(t.cost:ℝ)^2)
  have hV0 : 0≤ V := hmom ▸ Finset.sum_nonneg (fun t _ => mul_nonneg (hq t) (sq_nonneg _))
  have hM0 : 0≤ M := hV0.trans hM
  have hμ : 0≤μ := div_nonneg (Finset.sum_nonneg (fun t _ => mul_nonneg (hq t) (Nat.cast_nonneg _))) hmass0.le
  have hcμ : μ≤2*M := by
    apply (div_le_iff₀ hmass0).mpr
    calc _ ≤ ∑ t, q t*(c t:ℝ)^2 := by
            apply Finset.sum_le_sum
            intro t _
            have ht : (1:ℝ) ≤ c t := by exact_mod_cast t.val.cost_pos
            apply mul_le_mul_of_nonneg_left _ (hq t)
            nlinarith only [ht,sq_nonneg ((c t:ℝ)-1)]
         _ = V := hmom
         _ ≤ M := hM
         _ ≤ _ := by rw [hmass]; nlinarith only [mul_le_mul_of_nonneg_left hv0 hM0]
  have hk : (k:ℝ) ≤ (j:ℝ)*(2*M) :=
    (Nat.floor_le (by positivity : 0≤(j:ℝ)*μ)).trans (mul_le_mul_of_nonneg_left hcμ (Nat.cast_nonneg _))
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  refine ⟨β,?_,?_⟩
  · have hh := coefficient_loss hd hdm hg b L D S hb k (2*k+1) hv hu
    apply hh.trans (div_le_div_of_nonneg_right ?_ hd'.le)
    push_cast
    apply add_le_add_right
    exact mul_le_mul (by linarith only [hk]) hM hV0 (by positivity)
  let total (a : Fin j → f.support) := ∑ i, c (a i)
  let diff (a : Fin j → f.support) := extensionAt γ f d m (total a)-extensionAt γ f d m k
  let coeff (a : Fin j → f.support) := (∏ i, f (a i).val)*diff a
  let W := Fin j → f.support
  have hsum : (∑ a : W, (coeff a)^2*(2*γ^(total a))) ≤ 2*A^2*(2*((j:ℝ)*V+1)) := by
    have hc := word_rounded_center j q c hq hmass0 (hmass.le.trans hu)
    change (∑ a : W,(∏ i, q (a i))*((total a:ℝ)-k)^2) ≤ _ at hc
    rw [hmom] at hc
    apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity : 0≤2*A^2))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have hw := extensionAt_lipschitz hd hdm hg b L D S hb (total a) k
    exact centered_coefficient_sq hg f a hw
  have hsec := residual_frob_le hd (hd.trans_le hdm) hg hcal f (retained_support_proper b L D S hb) hj k
  exact (hsec.trans (mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg d))).trans
    (centered_constant hd' hV0 hM j)

open private calibrated_backtrack_inputs from roadmap.critical_window_construction
open Quantitative.polynomialWitness

/-- On both critical schedules, a deterministic scalar of order j/d times the
previous horizontal level accounts for the part of the finite correction with
quadratic-in-j energy. The same scalar leaves squared energy of order j/d,
with no cutoff on j. -/
theorem calibrated_centered_backtrack {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c) :
    let S := (witness hε hu).size
    let M : ℝ := 300000000
    ∀ᶠ d : ℕ in atTop, ∀ j : ℕ, 0< j → ∃ β : ℝ,
      |β| ≤ (1+(10*(j:ℝ)*M+7)*M)/d ∧
      (∫ v : Fin (m d) → Fin d → ℝ,
        let f := retainedWith ε c S d
        let X := backtrackNormCorrection f (j+1) v-β • horizontalRecurrenceLevel f j v
        frobInner X X ∂gaussianSample d (m d)) ≤ 100*M^2*((j:ℝ)*M+1)/d := by
  intro S M
  filter_upwards [calibrated_backtrack_inputs hε hu hs hmc,eventually_ge_atTop (2:ℕ)]
    with d ⟨hd,hm,hc,hv,hu,hM⟩ hd2 j hj
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd2
  have hv' : (1/2:ℝ) ≤ 1-1/(d:ℝ) := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hd'
    linarith
  exact centered_level_energy hd hm (by unfold aspect; positivity) (by unfold aspect; ring)
    (c d) (degree ε d) (12*degree ε d+2) (S d) hc hj (hv'.trans hv) hv hu hM

end EllipsoidFitting.Roadmap.Backtrack

end
