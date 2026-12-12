import quantitative.escape_length
import quantitative.polynomial
import graph.polynomial.horizon
import quantitative.witness_calibration
import graph.polynomial.terminal_chain
import graph.norm.correction
import graph.offdiag.lift

/-!
# Spectral escape

This module collects the following parts, each in its own section:

- `escape_length`: Length of the exterior Chebyshev detector
- `horizon_limits`: Collision accuracy on the inverse-cubic activation scale
- `norm_correction`: Uniform finite-label correction at polynomial degree
- `spectral_escape`: Spectral escape in the signed horizontal recurrence
-/

/-! ## `escape_length` -/

section

/-! # Length of the exterior Chebyshev detector

At degree `D = 12 K + 2`, a factor `1 + 1/(2D)` exceeds dimension after
order `D log d` steps. The same length contains all activation modes.
-/

open Filter
namespace EllipsoidFitting.Quantitative

/-- Explicit upper bound for the terminal degree, including integer rounding. -/
theorem polynomialEscapeLength_le (K : ℕ → ℕ) (d : ℕ) :
    (polynomialEscapeLength K d : ℝ) ≤
      (12*(K d:ℝ)+2)*(2+8*Real.log ((d:ℝ)+1)) := by
  have hl : 0 ≤ Real.log ((d:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) d])
  have hc := (Nat.ceil_lt_add_one (show 0 ≤ 8*(12*(K d:ℝ)+2)*Real.log ((d:ℝ)+1) by positivity)).le
  dsimp only [polynomialEscapeLength]
  push_cast
  nlinarith only [hc, Nat.cast_nonneg (α:=ℝ) (K d)]

/-- The multiplicative escape exceeds dimension at the terminal mode. -/
theorem polynomialEscapeLength_growth (K : ℕ → ℕ) : ∀ᶠ d : ℕ in atTop,
    (d:ℝ) < (1+1/(2*(12*(K d:ℝ)+2)))^(polynomialEscapeLength K d) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  let D := 12*(K d:ℝ)+2
  let a := 1/(2*D)
  let L := polynomialEscapeLength K d
  have hD : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α:=ℝ) (K d)]
  have hDp : 0 < D := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by dsimp [a]; rw [div_le_one (by positivity)]; linarith
  have hb : 0 < 1+a := by linarith
  have hlog : a/2 ≤ Real.log (1+a) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
    rw [Real.log_inv] at h
    have he : 1 - (1+a)⁻¹ = a/(1+a) := by field_simp; ring
    have hr : a/2 ≤ a/(1+a) := div_le_div_of_nonneg_left ha.le hb (by linarith)
    linarith only [h, hr, he]
  have hL : 8*D*Real.log ((d:ℝ)+1) ≤ (L:ℝ) := by
    change _ ≤ ((12*K d+2+⌈8*D*Real.log ((d:ℝ)+1)⌉₊ : ℕ) : ℝ)
    rw [Nat.cast_add]
    exact (Nat.le_ceil _).trans (by linarith [Nat.cast_nonneg (α:=ℝ) (12*K d+2)])
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hl := Real.strictMonoOn_log (Set.mem_Ioi.mpr hdp)
    (Set.mem_Ioi.mpr (by linarith : 0 < (d:ℝ)+1)) (by linarith : (d:ℝ) < (d:ℝ)+1)
  have hp : Real.log (d:ℝ) < Real.log (1+a)*(L:ℝ) := by
    calc
      _ < Real.log ((d:ℝ)+1) := hl
      _ ≤ 2*Real.log ((d:ℝ)+1) := by
        linarith only [Real.log_nonneg (by linarith : 1 ≤ (d:ℝ)+1)]
      _ = (a/2)*(8*D*Real.log ((d:ℝ)+1)) := by dsimp [a]; field_simp; ring
      _ ≤ _ := mul_le_mul hlog hL
        (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) (by linarith)
  change (d:ℝ) < (1+a)^L
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb, ← Real.exp_log hdp]
  exact Real.exp_lt_exp.mpr hp

end EllipsoidFitting.Quantitative

end

/-! ## `horizon_limits` -/

section

/-! # Collision accuracy on the inverse-cubic activation scale

At collision radius `K⁻⁵`, the linear propagation bound has order `K⁻⁴`.
The conclusion holds for any degree schedule tending to infinity. -/

open Filter Topology Asymptotics Matrix MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Graph.ProperRecursion
open Quantitative OriginalEstimatesProof

/-- Uniform operator-norm accuracy requested of the compensated collisions. -/
noncomputable def polynomialCollisionRadius (K : ℕ → ℕ) (d : ℕ) : ℝ := (K d : ℝ)^(-(5:ℝ))

/-- The horizon radius obtained from the finite linear propagation estimate. -/
noncomputable def polynomialHorizonRadius (K : ℕ → ℕ) (d : ℕ) : ℝ :=
  540008 * (((12*K d+2 : ℕ):ℝ)+1) * Real.exp 2 * polynomialCollisionRadius K d

theorem polynomialHorizonRadius_isLittleO {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    polynomialHorizonRadius K =o[atTop] inverseDegreeCube K := by
  apply IsBigO.trans_isLittleO (g := fun d => (K d:ℝ)^(-(4:ℝ))) _
    (quadraticDegree.neg_power hK (by norm_num))
  apply IsBigO.of_bound (540008 * 15 * Real.exp 2)
  filter_upwards [hK.eventually_ge_atTop 1] with d hk
  have hkR : (1:ℝ) ≤ K d := by exact_mod_cast hk
  have hk0 : 0 < (K d:ℝ) := by linarith
  have hD : (((12*K d+2 : ℕ):ℝ)+1) ≤ 15*(K d:ℝ) := by push_cast; linarith
  have hpow : (K d : ℝ) * (K d:ℝ)^(-(5:ℝ)) = (K d:ℝ)^(-(4:ℝ)) := by
    nth_rw 1 [← Real.rpow_one (K d:ℝ)]
    rw [← Real.rpow_add hk0]
    norm_num
  dsimp only [polynomialHorizonRadius, polynomialCollisionRadius]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← hpow]
  calc
    _ ≤ 540008 * (15*(K d:ℝ)) * Real.exp 2 * (K d:ℝ)^(-(5:ℝ)) := by gcongr
    _ = _ := by ring

private theorem thin_spectral_edge {K : ℕ → ℕ} (hK : Tendsto K atTop atTop) :
    ∀ᶠ d in atTop, inverseDegreeEighth K d ≤ 1 ∧
      (((12*K d+2 : ℕ):ℝ))^2 * inverseDegreeEighth K d ≤ 1 := by
  filter_upwards [hK.eventually_ge_atTop 3] with d hk
  have hkR : (3:ℝ) ≤ K d := by exact_mod_cast hk
  have hk1 : 1 ≤ (K d:ℝ) := by linarith
  have hk0 : 0 < (K d:ℝ) := by linarith
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hkR 3
  have hD : (((12*K d+2 : ℕ):ℝ)) ≤ (K d:ℝ)^4 := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hc hk0.le, hkR]
  simp only [inverseDegreeEighth, Real.rpow_neg hk0.le, Real.rpow_ofNat]
  constructor
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ hk1)
  · rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hD 2).trans_eq (by ring)

/-- The seed's spectral estimate and its joint signed collision estimate imply
vanishing Gaussian horizon failure at a radius negligible on the slack scale. -/
theorem activation_horizon_failure_at_margin (K m : ℕ → ℕ) (f : ℕ → DerivationTree →₀ ℝ)
    (τ : ℕ → ℝ) (hτ : ∀ᶠ d in atTop, 0 ≤ τ d ∧ τ d ≤ 1 ∧ ((12*K d+2 : ℕ) : ℝ)^2 * τ d ≤ 1)
    (hQ : Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
      (evaluate v (f d)) (2 + τ d)}) atTop (𝓝 0))
    (hc : Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (12*K d+2),
      polynomialCollisionRadius K d < ‖semicircleCollision (f d) s v‖}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
      (horizonErr (activationCoefficients (K d) 0) (positiveLocalizedActivation (K d))
        (evaluate v (f d)) (evaluateFramed v (properHorizontalPolynomial
          (activationCoefficients (K d)) (12*K d+2) (f d))))
      (polynomialHorizonRadius K d)}) atTop (𝓝 0) := by
  have hupper := hQ.add hc
  simp only [zero_add] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hτ] with d hd
  exact activation_horizon_failure_le_collision_failure d (m d) (K d) (f d)
    hd.1 hd.2.1 hd.2.2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- The seed's spectral estimate and its joint signed collision estimate imply
vanishing Gaussian horizon failure at a radius negligible on the slack scale. -/
theorem activation_horizon_failure_tendsto_polynomial (K m : ℕ → ℕ) (f : ℕ → DerivationTree →₀ ℝ)
    (hK : Tendsto K atTop atTop)
    (hQ : Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
      (evaluate v (f d)) (2 + inverseDegreeEighth K d)}) atTop (𝓝 0))
    (hc : Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (12*K d+2),
      polynomialCollisionRadius K d < ‖semicircleCollision (f d) s v‖}) atTop (𝓝 0)) :
    Tendsto (fun d => gaussianSample d (m d) {v | ¬ QFBound
      (horizonErr (activationCoefficients (K d) 0) (positiveLocalizedActivation (K d))
        (evaluate v (f d)) (evaluateFramed v (properHorizontalPolynomial
          (activationCoefficients (K d)) (12*K d+2) (f d))))
      (polynomialHorizonRadius K d)}) atTop (𝓝 0) :=
  activation_horizon_failure_at_margin K m f (inverseDegreeEighth K)
    ((thin_spectral_edge hK).mono fun _ h => ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, h⟩)
    hQ hc

end EllipsoidFitting.Graph.ProperRecursion

end

/-! ## `norm_correction` -/

section

/-! # Uniform finite-label correction at polynomial degree

The signed coefficient of each supported tail is a graph-class average of two
injective extension ratios. Pair covariance bounds the resulting weighted
chain by the square of its uniform coefficient error, including at degree one. -/

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.HorizontalJoin
open Quantitative ProperRecursion OriginalEstimatesProof FramedShape

private theorem coefficient_error {d m a b U : ℕ} (hd : 0< d) (hm : d ≤ m) {γ : ℝ} (hγ : 0 ≤ γ)
    (f : DerivationTree →₀ ℝ)
    (hv : 1-1/(d:ℝ) ≤ leadingVariance γ f ∧ leadingVariance γ f ≤ 1)
    (hU : ∀ t ∈ f.support, a+t.cost ≤ U ∧ b+2*t.cost ≤ U) :
    |weightedCovariance γ f (fun C => finiteExtensionRatio m a (graphClassCost C) *
      finiteExtensionRatio d b (2*graphClassCost C)) - 1| ≤ (1+2*(U:ℝ)^2)/d := by
  let T := f.support.image Cactus.graphClass
  let w := fun C => Cactus.classWeight γ C*(∑ t ∈ f.support with Cactus.graphClass t=C, f t)^2
  let r := fun C => finiteExtensionRatio m a (graphClassCost C)*finiteExtensionRatio d b (2*graphClassCost C)
  have hw (C) : 0 ≤ w C := mul_nonneg (Cactus.classWeight_nonneg hγ C) (sq_nonneg _)
  have he : (∑ C ∈ T, w C) = leadingVariance γ f := (leadingVariance_eq_sum_class_squares γ f).symm
  have he' : weightedCovariance γ f r = ∑ C ∈ T, w C*r C := by
    rw [weightedCovariance_eq_classes]
    apply Finset.sum_congr rfl
    intro C _
    dsimp [w]; ring
  let e := 2*(U:ℝ)^2/d
  have hs (C) (hC : C∈T) : 0 ≤ 1-r C ∧ 1-r C ≤ e := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hC
    let x := finiteExtensionRatio m a t.cost
    let y := finiteExtensionRatio d b (2*t.cost)
    have hx := finiteExtensionRatio_deficit_le (hd.trans_le hm) a t.cost
    have hy := finiteExtensionRatio_deficit_le hd b (2*t.cost)
    have hx0 := finiteExtensionRatio_nonneg m a t.cost
    have hy0 := finiteExtensionRatio_nonneg d b (2*t.cost)
    have hb := (hU t ht)
    have hmR : 0<(d:ℝ) := by exact_mod_cast hd
    have hm' : (d:ℝ) ≤ m := by exact_mod_cast hm
    have ha := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr hb.1 : ((a+t.cost:ℕ):ℝ) ≤ U) 2
    have hc := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr hb.2 : ((b+2*t.cost:ℕ):ℝ) ≤ U) 2
    have hx' := hx.2.trans ((div_le_div_of_nonneg_right ha (Nat.cast_nonneg m)).trans
      (div_le_div_of_nonneg_left (sq_nonneg (U:ℝ)) hmR hm'))
    have hy' := hy.2.trans (div_le_div_of_nonneg_right hc hmR.le)
    change 0 ≤ 1-x*y ∧ 1-x*y ≤ 2*(U:ℝ)^2/d
    change 0 ≤ 1-x ∧ _ at hx
    change 0 ≤ 1-y ∧ _ at hy
    change 0 ≤ x at hx0
    change 1-x ≤ _ at hx'
    change 1-y ≤ _ at hy'
    refine ⟨by nlinarith only [hx.1,mul_nonneg hx0 hy.1], ?_⟩
    calc
      1-x*y ≤ (1-x)+(1-y) := by nlinarith only [mul_nonneg hx.1 hy.1]
      _ ≤ _ := (add_le_add hx' hy').trans_eq (by ring)
  have hsum : leadingVariance γ f-weightedCovariance γ f r=∑ C ∈ T, w C*(1-r C) := by
    simp_rw [mul_sub,mul_one]; rw [Finset.sum_sub_distrib,he,he']
  have hpos : 0 ≤ leadingVariance γ f-weightedCovariance γ f r := by
    rw [hsum]; exact Finset.sum_nonneg (fun C hC => mul_nonneg (hw C) (hs C hC).1)
  have hle : leadingVariance γ f-weightedCovariance γ f r ≤ e := by
    rw [hsum]
    calc
      _ ≤ ∑ C ∈ T, w C*e := Finset.sum_le_sum (fun C hC => mul_le_mul_of_nonneg_left (hs C hC).2 (hw C))
      _ ≤ e := by rw [← Finset.sum_mul,he]; exact mul_le_of_le_one_left (by dsimp [e]; positivity) hv.2
  change |weightedCovariance γ f r-1| ≤ _
  rw [abs_of_nonpos (by linarith only [hpos,hv.2])]
  dsimp [e] at hle
  rw [add_div]
  linarith only [hv.1,hle]

private theorem correction_energy {d m J V s : ℕ} (hd : 0< d) (hm : d ≤ m) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (hv : 1-1/(d:ℝ) ≤ leadingVariance γ f ∧ leadingVariance γ f ≤ 1)
    (hM : VerticalTailVariance.orderedMass γ f ≤ 1)
    (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hsiz : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ V)
    (hs : s∈Finset.Ico 1 J) :
    (∫ v : Fin m → Fin d → ℝ, (backtrackNormCorrection f s v ^ 2).trace ∂gaussianSample d m) ≤ 2*(d:ℝ)*((1+2*(((J+2)*V:ℕ):ℝ)^2)/d)^2 := by
  have hsp := Finset.mem_Ico.mp hs
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  let U := (J+2)*V
  let B := (1+2*(U:ℝ)^2)/d
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht (t) (ht : t∈f.support) : 3*t.cost+1 ≤ V := by simpa only [Cactus.encode_vertexCount] using hsiz t ht
  cases s with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      have hU (t) (h : t∈f.support) : 0+t.cost ≤ U ∧ 1+2*t.cost ≤ U := by
        have hV : V ≤ U := by dsimp [U]; exact Nat.le_mul_of_pos_left V (by omega)
        have := ht t h; omega
      have he := coefficient_error (a:=0) (b:=1) hd hm hγ f hv hU
      change |normTerminalCoefficient γ f d m-1| ≤ B at he
      have hp := (sq_le_sq₀ (abs_nonneg _) hB).mpr he
      rw [sq_abs] at hp
      simp_rw [backtrackNormCorrection_one_eq_scalar hd (hd.trans_le hm) hcal,smul_pow,Matrix.trace_smul]
      simp only [one_pow,Matrix.trace_one,Fintype.card_fin, integral_const,probReal_univ,smul_eq_mul]
      change _ ≤ 2*(d:ℝ)*B^2
      nlinarith only [mul_le_mul_of_nonneg_right hp hdR.le, mul_nonneg hdR.le (sq_nonneg B)]
    | succ n =>
      let w := fun ν => normTailCoefficient γ f ν d m-1
      have hw (a : Fin (n+1) → f.support) :
          |w (chain (List.ofFn (fun i => Cactus.encode (a i).val)))| ≤ B := by
        let ν := chain (List.ofFn (fun i => Cactus.encode (a i).val))
        have hp := horizontalChain_vertexCount_le_vertex_budget f (Nat.succ_pos n) hsiz a
        change ν.toShape.squares+ν.toShape.circles ≤ (n+1)*V at hp
        apply coefficient_error (a:=ν.toShape.squares) (b:=ν.toShape.circles) hd hm hγ f hv
        intro t ht'
        have h := ht t ht'
        have hbudget : (n+1)*V+V ≤ U := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      have hsec := TerminalChain.weighted_word_second_moment hd hγ hcal.le f hf (n+1) (Nat.succ_pos n) w hB hw
      have hm0 : 0 ≤ VerticalTailVariance.orderedMass γ f := Finset.sum_nonneg (fun _ _ => by positivity)
      have hsec' := (div_le_iff₀ hdR).mp (hsec.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_one₀ hm0 hM (n:=n+1)) (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg B)))
      let A := fun v : Fin m → Fin d → ℝ => backtrackNormCorrection f (n+2) v
      have ha (v) : A v = weightedHorizontalWord f w (n+1) v := by
        dsimp only [A]
        rw [backtrackNormCorrection_firstTail hd (hd.trans_le hm) hcal,weightedHorizontalWord_eq_sum]
      have htrace (v) : ((A v)^2).trace = ∑ i, ∑ k, (A v i k)^2 := by
        have hh := backtrackNormCorrection_isSymm hd (hd.trans_le hm) hcal f (by omega : 0< n+2) v
        change (A v).IsSymm at hh
        simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        rw [hh.apply k i]
      have hint (i k) : Integrable (fun v => (A v i k)^2) (gaussianSample d m) :=
        ((backtrackNormCorrection_isPolyFn hd (hd.trans_le hm) hcal f (by omega : 0< n+2) i k).pow 2).integrable
      change (∫ v, ((A v)^2).trace ∂gaussianSample d m) ≤ 2*(d:ℝ)*B^2
      simp_rw [htrace]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => hint i k))]
      simp_rw [integral_finsetSum _ (fun k _ => hint _ k),ha,weightedHorizontalWord_eq_sum,
        Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      linarith only [hsec']



private theorem correction_union {d m J V : ℕ} (hd : 0 < d) (hm : d ≤ m) {γ : ℝ} (hγ : 0 ≤ γ)
    (hcal : (m:ℝ)/(d:ℝ)^2=γ/2) (f : DerivationTree →₀ ℝ)
    (hv : 1-1/(d:ℝ) ≤ leadingVariance γ f ∧ leadingVariance γ f ≤ 1)
    (hM : VerticalTailVariance.orderedMass γ f ≤ 1)
    (hf : ∀ t ∈ f.support, Cactus.Proper t)
    (hsiz : ∀ t ∈ f.support, (Cactus.encode t).toShape.vertexCount ≤ V)
    {r : ℝ} (hr : 0< r) :
    gaussianSample d m {v | ∃ s ∈ Finset.Ico 1 J, r < ‖backtrackNormCorrection f s v‖} ≤
      ENNReal.ofReal ((J:ℝ)*2*d*((1+2*(((J+2)*V:ℕ):ℝ)^2)/d)^2/r^2) := by
  let μ := gaussianSample d m
  let A := fun s (v : Fin m → Fin d → ℝ) => backtrackNormCorrection f s v
  let T := fun s v => ((A s v)^2).trace
  let B := (1+2*(((J+2)*V:ℕ):ℝ)^2)/d
  let bad := fun s => {v | r < ‖A s v‖}
  have hsingle (s : ℕ) (hs : s ∈ Finset.Ico 1 J) : μ (bad s) ≤ ENNReal.ofReal (2*(d:ℝ)*B^2/r^2) := by
    have hs' : 0< s := (Finset.mem_Ico.mp hs).1
    have hnorm (v) : ‖A s v‖^2 ≤ T s v :=
      norm_even_le_symmetric_trace (backtrackNormCorrection_isSymm hd (hd.trans_le hm) hcal f hs' v)
        (by decide : 0<1)
    let E := {v | r^2 ≤ T s v}
    have hsub : bad s ⊆ E := fun v h => (pow_le_pow_left₀ hr.le (le_of_lt h) 2).trans (hnorm v)
    have hT : Integrable (T s) μ := (IsPolyFn.trace_pow
      (backtrackNormCorrection_isPolyFn hd (hd.trans_le hm) hcal f hs') 2).integrable
    have hmark : r^2*μ.real E ≤ ∫ v, T s v ∂μ := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun v => (sq_nonneg _).trans (hnorm v)) hT _
    exact (measure_mono hsub).trans ((ofReal_measureReal (measure_ne_top μ E)).symm.le.trans
      (ENNReal.ofReal_le_ofReal ((le_div_iff₀ (sq_pos_of_pos hr)).mpr
        (by rw [mul_comm]; exact hmark.trans (correction_energy hd hm hγ hcal f hv hM hf hsiz hs)))))
  have hsub : {v | ∃ s ∈ Finset.Ico 1 J, r < ‖A s v‖} ⊆ ⋃ s ∈ Finset.Ico 1 J, bad s := by
    rintro v ⟨s, hs, h⟩
    exact Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hs,h⟩⟩
  apply ((measure_mono hsub).trans (measure_biUnion_finset_le _ _)).trans
  apply (Finset.sum_le_sum hsingle).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const,
    Nat.card_Ico, nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  have hc : ((J-1:ℕ):ℝ) ≤ J := by exact_mod_cast Nat.sub_le J 1
  have hh := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*(d:ℝ)*B^2/r^2)
  apply hh.trans_eq
  dsimp [B]; ring

theorem escape_length_le_square {d : ℕ} (hd : 1 ≤ d) :
    (polynomialEscapeLength polynomialDegree d : ℝ)+2 ≤ 35000*(polynomialDegree d : ℝ)^2 := by
  let k : ℝ := polynomialDegree d
  have hD : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hk : 1 ≤ k := (Real.one_le_rpow hD polynomialExponent_pos.le).trans (polynomialDegree.bounds hd).1
  have hdp : 0<(d:ℝ) := zero_lt_one.trans_le hD
  have hkp : 0< k := zero_lt_one.trans_le hk
  -- Only `d ≤ K^300` is used, which holds for every `polynomialRoot ≤ 300`.
  have hdim : (d:ℝ) ≤ k^300 := polynomialDegree.dimension_le_three_hundred d
  have hx : (d:ℝ)+1 ≤ 2*k^300 := by linarith only [hdim,hD]
  have hl := Real.log_le_log (by positivity : 0<(d:ℝ)+1) hx
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hkp.ne'),Real.log_pow] at hl
  have hlog : Real.log ((d:ℝ)+1) ≤ 301*k := by
    have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hlk := Real.log_le_sub_one_of_pos hkp
    norm_num1 at hl
    linarith only [hl,hl2,hlk,hk]
  have hJ := polynomialEscapeLength_le polynomialDegree d
  change _ ≤ (12*k+2)*(2+8*Real.log ((d:ℝ)+1)) at hJ
  have hmult := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 8))
    (by positivity : 0 ≤ 12*k+2)
  nlinarith only [hJ,hmult,mul_nonneg (sub_nonneg.mpr hk) hkp.le,sq_nonneg (k-1),hk]

/-- The variance compensation is uniformly negligible at every collision
level used by the polynomial-degree spectral detector. -/
theorem backtrack_correction_failure (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ)
    (hm : ∀ᶠ d in atTop, d ≤ m d) (hc : ∀ᶠ d in atTop, c d 1=0)
    (hv : ∀ᶠ d in atTop, let f := retained (c d) (polynomialDegree d) (12*polynomialDegree d+2) (polynomialWitness.size d)
      1-1/(d:ℝ) ≤ leadingVariance (aspect d (m d)) f ∧ leadingVariance (aspect d (m d)) f ≤ 1) :
    Tendsto (fun d => gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (polynomialEscapeLength polynomialDegree d),
      polynomialCollisionRadius polynomialDegree d/4 < ‖backtrackNormCorrection
        (retained (c d) (polynomialDegree d) (12*polynomialDegree d+2) (polynomialWitness.size d)) s v‖})
      atTop (𝓝 0) := by
  let C : ℝ := 3*polynomialSizeCutoff+4
  let F : ℝ := 1+2*(35000*C)^2
  let A : ℝ := 35000*32*F^2
  have hlim := ((polynomialDegree.pow_div_dimension 24 (t:=1) (by norm_num)).trans_tendsto
    (quadraticDegree.slack_tendsto polynomialDegree.tendsto_degree)).const_mul A
  simp only [mul_zero,Real.rpow_one] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim) (.of_forall fun _ => zero_le)
  filter_upwards [hm,hc,hv,eventually_ge_atTop (1:ℕ)] with d hm hc hv hd
  let k : ℝ := polynomialDegree d
  let J := polynomialEscapeLength polynomialDegree d
  let V := 3*polynomialWitness.size d+1
  let f := retained (c d) (polynomialDegree d) (12*polynomialDegree d+2) (polynomialWitness.size d)
  have hdp : 0<(d:ℝ) := by exact_mod_cast (by omega : 0< d)
  have hk1 : 1 ≤ k := (Real.one_le_rpow (Nat.one_le_cast.mpr hd) polynomialExponent_pos.le).trans
    (polynomialDegree.bounds hd).1
  have hkp : 0 < k := zero_lt_one.trans_le hk1
  have hr : 0 < polynomialCollisionRadius polynomialDegree d/4 := by
    unfold polynomialCollisionRadius
    positivity
  have hcal : (m d:ℝ)/(d:ℝ)^2=aspect d (m d)/2 := by unfold aspect; ring
  have hγ : 0 ≤ aspect d (m d) := by unfold aspect; positivity
  have hM : VerticalTailVariance.orderedMass (aspect d (m d)) f ≤ 1 := by
    have hh := hv.2
    rw [retained_leadingVariance_eq _ _ _ _ hc] at hh
    exact hh
  have hsize (t : DerivationTree) (ht : t∈f.support) : (Cactus.encode t).toShape.vertexCount ≤ V := by
    rw [Cactus.encode_vertexCount]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (retained_support_cost _ _ _ _ _ ht)) _
  apply (correction_union (J:=J) (by omega : 0< d) hm hγ hcal f hv hM (retained_support_proper _ _ _ _ hc) hsize hr).trans
  apply ENNReal.ofReal_le_ofReal
  have hJ := escape_length_le_square hd
  change (J:ℝ)+2 ≤ 35000*k^2 at hJ
  have hsize' := (localizedSizeCutoff_bounds (le_of_lt polynomialWitness.cutoff_pos) (polynomialDegree d)).2
  change (polynomialWitness.size d : ℝ) ≤ polynomialSizeCutoff*k+1 at hsize'
  have hV : (V:ℝ) ≤ C*k := by dsimp only [V,C]; push_cast; linarith only [hsize',hk1]
  have hC : 0< C := by norm_num [C,polynomialSizeCutoff]
  have hU : (((J+2)*V:ℕ):ℝ) ≤ (35000*C)*k^3 := by
    push_cast
    calc
      _ ≤ (35000*k^2)*(C*k) := mul_le_mul hJ hV (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hU2 := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) hU 2
  have hF : 1+2*(((J+2)*V:ℕ):ℝ)^2 ≤ F*k^6 := by
    dsimp [F]
    nlinarith only [hU2,one_le_pow₀ hk1 (n:=6)]
  have hB := pow_le_pow_left₀ (by positivity : 0 ≤ (1+2*(((J+2)*V:ℕ):ℝ)^2)/d)
    (div_le_div_of_nonneg_right hF hdp.le) 2
  have hJJ : (J:ℝ) ≤ 35000*k^2 := by linarith only [hJ]
  change (J:ℝ)*2*d*((1+2*(((J+2)*V:ℕ):ℝ)^2)/d)^2/(k^(-(5:ℝ))/4)^2 ≤ A*(k^24/d)
  rw [Real.rpow_neg hkp.le,Real.rpow_ofNat]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJJ (by norm_num : (0:ℝ)≤2)) hdp.le)
    hB (sq_nonneg _) (by positivity)) (sq_nonneg _))
  dsimp [A]
  field_simp
  ring_nf
  rfl

end EllipsoidFitting.Graph.HorizontalJoin

end

/-! ## `spectral_escape` -/

section

/-! # Spectral escape in the signed horizontal recurrence

Outside the enlarged semicircle edge, the scalar recurrence in an eigenvector
grows geometrically even after accounting for all its collision errors. One
terminal chain estimate can therefore control the retained spectral edge.
-/

open Matrix Polynomial MeasureTheory Filter Topology
open scoped BigOperators Matrix.Norms.L2Operator
namespace EllipsoidFitting.Graph.OriginalEstimatesProof
open ProperRecursion Quantitative

private theorem scalar_escape (z : ℕ → ℝ) (J : ℕ) {lam τ b r : ℝ}
    (hb : 0 < b) (hr : 0 ≤ r) (hroom : b^2 + r ≤ τ)
    (hedge : 2+τ < |lam|) (hz : z 0=1) (hz1 : z 1=lam)
    (hrec : ∀ j, j+2 ≤ J → |lam| * |z (j+1)| ≤ |z (j+2)| + |z j| + r) :
    (1+b)^J ≤ |z J| := by
  have hb1 : 0 < 1+b := by linarith
  have hcoeff : 1/(1+b) + (1+b) + r ≤ |lam| := by
    have he : 1/(1+b)+(1+b) = 2+b^2/(1+b) := by field_simp; ring
    have hs : b^2/(1+b) ≤ b^2 := div_le_self (sq_nonneg _) (by linarith)
    rw [he]
    linarith
  have step (n : ℕ) (hn : n+1 ≤ J) :
      (1+b)^(n+1) ≤ |z (n+1)| ∧ (1+b)*|z n| ≤ |z (n+1)| := by
    induction n with
    | zero =>
      have h := hcoeff.trans_eq (congrArg abs hz1.symm)
      have h₁ : 1+b ≤ |z 1| := by linarith only [h, hr, (one_div_pos.mpr hb1).le]
      simpa [hz] using And.intro h₁ h₁
    | succ j ih =>
      obtain ⟨hpow,hprev⟩ := ih (by omega)
      have hone : 1 ≤ |z (j+1)| := (one_le_pow₀ (by linarith : 1 ≤ 1+b)).trans hpow
      have hc := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg (z (j+1)))
      have hpay := le_mul_of_one_le_right hr hone
      have hprevious : |z j| ≤ (1/(1+b))*|z (j+1)| := by
        rw [one_div, inv_mul_eq_div]
        exact (le_div_iff₀ hb1).mpr ((mul_comm _ _).le.trans hprev)
      have hg : (1+b)*|z (j+1)| ≤ |z (j+2)| := by
        linarith only [hc, hpay, hprevious, hrec j hn]
      exact ⟨by rw [pow_succ, mul_comm]; exact (mul_le_mul_of_nonneg_left hpow hb1.le).trans hg, hg⟩
  cases J with
  | zero => simp [hz]
  | succ j => exact (step j le_rfl).1

/-- If the terminal chain norm is below the off-edge growth factor, the
true retained matrix has its spectrum in the requested interval. -/
theorem retained_edge_of_terminal_chain {d m J : ℕ} (f : DerivationTree →₀ ℝ)
    (v : Fin m → Fin d → ℝ) {τ b r : ℝ}
    (hb : 0 < b) (hr : 0 ≤ r) (hroom : b^2+r ≤ τ)
    (hc : ∀ s ∈ Finset.Ico 1 J, ‖semicircleCollision f s v‖ ≤ r)
    (hterminal : ‖horizontalRecurrenceLevel f J v‖ < (1+b)^J) :
    QFBound (evaluate v f) (2+τ) := by
  let Q := evaluate v f
  let H := fun s => horizontalRecurrenceLevel f s v
  have hsym := evaluate_isSymm f v
  have hHerm : Q.IsHermitian := isHermitian_iff_isSymm.mpr hsym
  have hev (i : Fin d) : |hHerm.eigenvalues i| ≤ 2+τ := by
    by_contra! hbad
    let lam := hHerm.eigenvalues i
    let e := hHerm.eigenvectorBasis i
    let x : Fin d → ℝ := e
    have hx : x ⬝ᵥ x = 1 := by
      have h := real_inner_self_eq_norm_sq e
      rw [hHerm.eigenvectorBasis.orthonormal.1 i, one_pow] at h
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using h
    have heig : Q *ᵥ x = lam • x := hHerm.mulVec_eigenvectorBasis i
    let form := fun (A : Mat d) => x ⬝ᵥ (A *ᵥ x)
    have hbound (A : Mat d) : |form A| ≤ ‖A‖ := by
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) x (A *ᵥ x)
      have hp := CompressedLiftGram.dotProduct_mulVec_self_le_l2_opNorm A x
      change (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ ‖A‖^2 * (x ⬝ᵥ x) at hp
      have h' : (form A)^2 ≤ (x ⬝ᵥ x) * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by
        simpa only [form,dotProduct,pow_two] using hCS
      rw [hx, one_mul] at h'
      rw [hx, mul_one] at hp
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ((sq_abs _).le.trans (h'.trans hp))
    have hleft (A : Mat d) : form (Q*A)=lam*form A := by
      dsimp only [form]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Q, ← Matrix.mulVec_transpose,
        show Qᵀ = Q from hsym, heig, smul_dotProduct, smul_eq_mul]
    have hz : form (H 0)=1 := by simpa only [H, horizontalRecurrenceLevel_zero, form, one_mulVec] using hx
    have ho : form (H 1)=lam := by
      change form (horizontalRecurrenceLevel f 1 v) = _
      rw [horizontalRecurrenceLevel_one]
      change x ⬝ᵥ (Q *ᵥ x) = _
      rw [heig, dotProduct_smul, smul_eq_mul, hx, mul_one]
    have hrec (j : ℕ) (hj : j+2 ≤ J) :
        |lam| * |form (H (j+1))| ≤ |form (H (j+2))| + |form (H j)| + r := by
      have he := congrArg form (horizontal_collision_recurrence f j v)
      change form (Q*H (j+1)) = form (H (j+2)+H j+semicircleCollision f (j+1) v) at he
      rw [hleft] at he
      have ha (A B : Mat d) : form (A+B)=form A+form B := by
        simp only [form,add_mulVec,dotProduct_add]
      rw [ha, ha] at he
      rw [← abs_mul, he]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
        ((hbound _).trans (hc _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))))
    exact (not_le_of_gt hterminal) ((scalar_escape (fun s => form (H s)) J hb hr hroom hbad hz ho hrec).trans
      (hbound _))
  have hf := QFBound_cfc hsym (f := id) (r := 2+τ) fun t ht => by
    rw [hHerm.spectrum_real_eq_range_eigenvalues] at ht
    obtain ⟨i, rfl⟩ := ht
    exact hev i
  rwa [cfc_id ℝ Q hHerm.isSelfAdjoint] at hf

/-- On the polynomial degree schedule the spectral failure is bounded by the
terminal chain failure and one joint collision failure, with path length
`O(K log d)`. -/
theorem polynomial_retained_edge_failure (m : ℕ → ℕ) (f : ℕ → DerivationTree →₀ ℝ) :
    ∀ᶠ d in atTop, gaussianSample d (m d) {v | ¬QFBound (evaluate v (f d))
      (2+polynomialEdgeMargin d)} ≤ gaussianSample d (m d)
        {v | (d:ℝ) < ‖horizontalRecurrenceLevel (f d) (polynomialEscapeLength polynomialDegree d) v‖} +
      gaussianSample d (m d) {v | ∃ s ∈ Finset.Ico 1 (polynomialEscapeLength polynomialDegree d),
        polynomialCollisionRadius polynomialDegree d < ‖semicircleCollision (f d) s v‖} := by
  filter_upwards [polynomialDegree.tendsto_degree.eventually_ge_atTop 10,
    polynomialEscapeLength_growth polynomialDegree] with d hk hlength
  let k : ℝ := polynomialDegree d
  let D := 12*k+2
  have hk10 : 10 ≤ k := by dsimp [k]; exact_mod_cast hk
  have hdp : 0 < D := by dsimp [D]; linarith
  have hroom : (1/(2*D))^2+polynomialCollisionRadius polynomialDegree d ≤ polynomialEdgeMargin d := by
    change (1/(2*D))^2+k^(-(5:ℝ)) ≤ 1/(2*D^2)
    have hkk : 0 < k := by linarith
    rw [Real.rpow_neg hkk.le, Real.rpow_ofNat]
    have hd' : D ≤ 14*k := by dsimp [D]; linarith
    have hds := pow_le_pow_left₀ hdp.le hd' 2
    have hks := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10) hk10 3
    have hk5 : 4*D^2 ≤ k^5 := by
      nlinarith only [hds, mul_le_mul_of_nonneg_right hks (sq_nonneg k), sq_nonneg k]
    field_simp
    nlinarith only [hk5, mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hk5)]
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro v hv
  by_cases ht : (d:ℝ) < ‖horizontalRecurrenceLevel (f d) (polynomialEscapeLength polynomialDegree d) v‖
  · exact Or.inl ht
  · apply Or.inr
    by_contra hc
    apply hv
    exact retained_edge_of_terminal_chain (f d) v (by positivity : 0 < 1/(2*D))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hroom
      (fun s hs => le_of_not_gt (fun h => hc ⟨s, hs, h⟩)) ((le_of_not_gt ht).trans_lt hlength)

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
