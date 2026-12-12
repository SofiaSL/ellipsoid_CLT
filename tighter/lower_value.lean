import Mathlib
import tighter.lower_final
import tighter.lower_duality
import tighter.gaussian_corollaries_conditional
import tighter.gaussian_opnorm
import tighter.comparison_conditional
import tighter.features_gaussian

/-!
# The lower value bound from the decoupled KS comparison and FIT_G (worker A03)

Replaces the coupled hypothesis `KSBoxComparisonHyp` + `GaussianWitnessHyp` by the same KS inputs
as the upper side, on the moving box `R_d^(a,b)` with barrier `B_{a,b}`:

* `KSMeanBound` (KS (25), decoupled): `|E Φ_W − E Φ_G| ≤ A`, `Φ_G` under A04's design;
* `KSVarianceW` (KS (26)): `Var Φ_W ≤ V`, plus `MemLp Φ_W 2` and integrability of `Φ_G`;
* FIT_G from A04's `fit_final_conditional` (`GordonMinMaxStatement`, `OpNormTail`).

Deterministic: `Φ_W(box closure; β) ≤ Φ_W(D, B; β, γ)`; `Φ_G(D, B; β, γ) ≤ 1250 β + 1_bad F_G(I,0)
+ ε F_G(I,0) + 2 γ d log(1/ε)` (KS Lemma 2.11 with A06's box barrier lemmas). Probabilistic:
`E[1_bad F] ≤ E F²/M + M P(bad)`, Gaussian anchor moments `E F_G(I,0) = 1 + 2β`,
`E F_G(I,0)² ≤ 6 + 8β²` (from A06's Gaussian feature moments), and Chebyshev for `Φ_W`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal BigOperators RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d n : ℕ}

/-! ### Adapters between the two objective conventions -/

theorem frobRidge_eq (R : Mat d) : frobRidge R = (2 / d) * frobInner R R := by
  rw [frobRidge, frobInner_eq_sum]; simp [sq]

theorem objF_eq_phiObj (Z : Fin n → Mat d) (β : ℝ) (R : Mat d) (c : ℝ) :
    objF frobPair frobRidge Z β R c = phiObj Z β R c := by
  unfold objF phiObj; simp only [frobPair_eq_frobInner, frobRidge_eq]

theorem quadFeature_eq_feature (g : Fin d → ℝ) : quadFeature g = feature d g := rfl

theorem boxDomain_subset_lowerBox {a b : ℝ} : boxDomain d a b ⊆ lowerBox d a b := by
  rintro R ⟨hH, hlo, hhi, htr⟩
  have hS : R.IsSymm := hH
  refine ⟨⟨hS, fun x => ?_⟩, ⟨?_, fun x => ?_⟩, htr⟩
  · have := hlo.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at this
    linarith
  · exact (isSymm_one.smul b).sub hS
  · have := hhi.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at this
    linarith

theorem phiVal_le_barrierPhi_box (Z : Fin n → Mat d) {a b β γ : ℝ} (ha : a < 1) (hb : 1 < b)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    phiVal Z β (lowerBox d a b) ≤
      barrierPhi (boxDomain d a b) frobPair frobRidge (boxBarrier a b) Z β γ := by
  have : Nonempty (boxDomain d a b × ℝ) := ⟨(⟨1, one_mem_boxDomain ha hb⟩, 0)⟩
  unfold barrierPhi
  refine le_ciInf fun p => ?_
  have h1 := phiVal_le_phiObj Z hβ (boxDomain_subset_lowerBox p.1.2) p.2
  have h2 := boxBarrier_nonneg ha hb p.1.2
  rw [objF_eq_phiObj]
  nlinarith

/-- The FIT_G witness lies in the open box `(f/98, 2450/f)`. -/
theorem mem_boxDomain_of_fit {f : ℝ} (hf : 0 < f) {RG : Mat d} (htr : RG.trace = d)
    (hlo : LoewnerLB RG (f / 49)) (hhi : LoewnerUB RG (1225 / f)) :
    RG ∈ boxDomain d (f / 98) (2450 / f) := by
  have hH : RG.IsHermitian := hlo.1
  refine ⟨hH, ?_, ?_, htr⟩
  · refine PosDef.of_dotProduct_mulVec_pos (show (RG - (f / 98) • (1 : Mat d)).IsSymm from
      hlo.1.sub (isSymm_one.smul _)) fun x hx => ?_
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have h1 := hlo.2 x
    have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dot_self_nonneg x)
      (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
    nlinarith
  · refine PosDef.of_dotProduct_mulVec_pos (show ((2450 / f) • (1 : Mat d) - RG).IsSymm from
      (isSymm_one.smul _).sub hlo.1) fun x hx => ?_
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    have h1 := hhi.2 x
    have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dot_self_nonneg x)
      (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
    have : 1225 / f < 2450 / f := by
      rw [div_lt_div_iff_of_pos_right hf]; norm_num
    nlinarith

/-- KS Lemma 2.11 on the box plus the witness: pointwise bound for the Gaussian barrier value. -/
theorem barrierPhi_box_le (Z : Fin n → Mat d) {f β γ ε : ℝ} (hd : 0 < d) (hf : 0 < f) (hf1 : f < 1)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    barrierPhi (boxDomain d (f / 98) (2450 / f)) frobPair frobRidge (boxBarrier (f / 98) (2450 / f))
        Z β γ ≤
      ridgePhi (boxDomain d (f / 98) (2450 / f)) frobPair frobRidge Z β +
        (ε * objF frobPair frobRidge Z β 1 0 + γ * (2 * d) * Real.log (1 / ε)) := by
  have ha : f / 98 < 1 := by linarith
  have hb : 1 < 2450 / f := by rw [lt_div_iff₀ hf]; linarith
  have h := barrierPhi_le_ridgePhi_add (pair := frobPair) (Z := Z) (ρ := frobRidge)
    (D := boxDomain d (f / 98) (2450 / f)) (B := boxBarrier (f / 98) (2450 / f)) (ϑ := 2 * d)
    ⟨1, one_mem_boxDomain ha hb⟩ hβ hγ frobRidge_nonneg
    (fun θ hθ => boxBarrier_nonneg ha hb hθ) hε0 hε1 (θr := 1) 0
    (fun θ hθ => contract_mem_boxDomain ha hb hθ hε0 hε1)
    (fun θ _ => frobRidge_segment_le θ 1 hε0.le hε1.le)
    (fun θ hθ => boxBarrier_contract_le ha hb hθ hε0 hε1)
  rw [boxBarrier_one ha hb, mul_zero, add_zero] at h
  exact h

theorem ridgePhi_box_le_of_fit {k : ℕ} (X : Fin k → MatE d) {f β : ℝ} (hd : 0 < d) (hf : 0 < f)
    (hβ : 0 ≤ β) (hfit : HasWellConditionedFit d f X) :
    ridgePhi (boxDomain d (f / 98) (2450 / f)) frobPair frobRidge (featG X) β ≤ 1250 * β := by
  obtain ⟨RG, htr, h0, hlo, hhi, hF⟩ := hfit
  have hmem := mem_boxDomain_of_fit hf htr hlo hhi
  refine (ridgePhi_le_objF hβ frobRidge_nonneg hmem 0).trans ?_
  rw [objF_eq_phiObj]
  unfold phiObj
  simp only [h0, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, zero_add, add_zero]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have : (2 / (d : ℝ)) * frobInner RG RG ≤ 1250 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd']; linarith
  nlinarith

theorem ridgePhi_box_le_anchor (Z : Fin n → Mat d) {f β : ℝ} (hf : 0 < f) (hf1 : f < 1)
    (hβ : 0 ≤ β) :
    ridgePhi (boxDomain d (f / 98) (2450 / f)) frobPair frobRidge Z β ≤
      objF frobPair frobRidge Z β 1 0 := by
  have ha : f / 98 < 1 := by linarith
  have hb : 1 < 2450 / f := by rw [lt_div_iff₀ hf]; linarith
  exact ridgePhi_le_objF hβ frobRidge_nonneg (one_mem_boxDomain ha hb) 0

/-! ### Gaussian anchor moments under A04's design -/

/-- `y(x) = ⟨G(x), I⟩` for one Gaussian feature row. -/
noncomputable def anchorY (x : MatE d) : ℝ := frobPair (gaussRow x) 1

theorem continuous_anchorY : Continuous (anchorY (d := d)) :=
  (continuous_frobPair_left 1).comp continuous_gaussRow

theorem sum_sym_one_sq : ∑ i, ∑ j, ((1 / 2 : ℝ) • ((1 : Mat d) + (1 : Mat d)ᵀ)) i j ^ 2 = d := by
  have : (1 / 2 : ℝ) • ((1 : Mat d) + (1 : Mat d)ᵀ) = 1 := by
    rw [transpose_one, ← two_smul ℝ (1 : Mat d), smul_smul]; norm_num
  rw [this]
  simp only [Matrix.one_apply, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  simp

theorem integrable_anchorY_pow4 : Integrable (fun x => anchorY (d := d) x ^ 4) (stdGaussian (MatE d)) := by
  set c : Fin d × Fin d → ℝ := fun p =>
    Real.sqrt (2 / d) * ((1 / 2 : ℝ) • ((1 : Mat d) + (1 : Mat d)ᵀ)) p.1 p.2
  unfold anchorY
  rw [← map_pi_eq_stdGaussian, integrable_map_measure
    (by apply Measurable.aestronglyMeasurable; simp only [frobPair_gaussRow]; fun_prop)
    (by fun_prop)]
  have hco : ∀ p : Fin d × Fin d, MemLp (fun y : Fin d × Fin d → ℝ => y p) 4
      (Measure.pi fun _ : Fin d × Fin d => gaussianReal 0 1) := fun p =>
    (memLp_id_gaussianReal (μ := 0) (v := 1) 4).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d × Fin d => gaussianReal 0 1) p)
  have hL : MemLp (fun y : Fin d × Fin d → ℝ => ∑ p, c p * y p) 4
      (Measure.pi fun _ : Fin d × Fin d => gaussianReal 0 1) :=
    memLp_finsetSum _ fun p _ => (hco p).const_mul _
  have := hL.integrable_norm_pow (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply, frobPair_gaussRow, Real.norm_eq_abs]
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]

theorem integral_anchorY_sq (hd : 0 < d) : ∫ x, anchorY (d := d) x ^ 2 ∂stdGaussian (MatE d) = 2 := by
  have := (gaussian_feature_moments (d := d) 1).2
  unfold anchorY
  rw [this, sum_sym_one_sq]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

theorem integral_anchorY_pow4 (hd : 0 < d) :
    ∫ x, anchorY (d := d) x ^ 4 ∂stdGaussian (MatE d) ≤ 12 := by
  have := gaussian_feature_F1 (d := d) 1
  unfold anchorY
  refine this.trans (le_of_eq ?_)
  have h1 : ∑ i : Fin d, ∑ j : Fin d, (1 : Mat d) i j ^ 2 = d := by
    simp only [Matrix.one_apply, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    simp
  rw [h1]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  norm_num

/-- The Gaussian anchor objective `F_G(I, 0; β) = (1/2n) ∑ yᵢ² + 2β`. -/
theorem objF_featG_anchor (hd : 0 < d) (X : Fin n → MatE d) (β : ℝ) :
    objF frobPair frobRidge (featG X) β 1 0 = (1 / (2 * n)) * ∑ i, anchorY (X i) ^ 2 + 2 * β := by
  unfold objF
  rw [frobRidge_one hd]
  simp only [featG_eq_gaussRow, anchorY, zero_sub, neg_sq]
  ring

theorem designMeasure_comp_eval {i : Fin n} {φ : MatE d → ℝ} (hφ : Integrable φ (stdGaussian (MatE d))) :
    Integrable (fun X : Fin n → MatE d => φ (X i)) (designMeasure (MatE d) n) ∧
      ∫ X, φ (X i) ∂designMeasure (MatE d) n = ∫ x, φ x ∂stdGaussian (MatE d) := by
  have hmp : MeasurePreserving (Function.eval i) (designMeasure (MatE d) n) (stdGaussian (MatE d)) :=
    measurePreserving_eval (fun _ : Fin n => stdGaussian (MatE d)) i
  refine ⟨hmp.integrable_comp_of_integrable hφ, ?_⟩
  rw [← hmp.map_eq] at hφ ⊢
  exact (integral_map (measurable_pi_apply i).aemeasurable hφ.1).symm

theorem anchor_moments (hd : 0 < d) (hn : 0 < n) (β : ℝ) :
    Integrable (fun X : Fin n → MatE d => objF frobPair frobRidge (featG X) β 1 0)
        (designMeasure (MatE d) n) ∧
    ∫ X, objF frobPair frobRidge (featG X) β 1 0 ∂designMeasure (MatE d) n = 1 + 2 * β ∧
    Integrable (fun X : Fin n → MatE d => (objF frobPair frobRidge (featG X) β 1 0) ^ 2)
        (designMeasure (MatE d) n) ∧
    ∫ X, (objF frobPair frobRidge (featG X) β 1 0) ^ 2 ∂designMeasure (MatE d) n ≤ 6 + 8 * β ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp_rw [objF_featG_anchor hd]
  have i2 : Integrable (fun x => anchorY (d := d) x ^ 2) (stdGaussian (MatE d)) :=
    integrable_frobPair_gaussRow_sq (d := d) 1
  have h2 := fun i : Fin n => designMeasure_comp_eval (n := n) (i := i) i2
  have h4 := fun i : Fin n => designMeasure_comp_eval (n := n) (i := i)
    (integrable_anchorY_pow4 (d := d))
  have hs2 : Integrable (fun X : Fin n → MatE d => ∑ i, anchorY (X i) ^ 2) (designMeasure (MatE d) n) :=
    integrable_finsetSum _ fun i _ => (h2 i).1
  have hs4 : Integrable (fun X : Fin n → MatE d => ∑ i, anchorY (X i) ^ 4) (designMeasure (MatE d) n) :=
    integrable_finsetSum _ fun i _ => (h4 i).1
  have hF : Integrable (fun X : Fin n → MatE d => (1 / (2 * n)) * ∑ i, anchorY (X i) ^ 2 + 2 * β)
      (designMeasure (MatE d) n) := (hs2.const_mul _).add (integrable_const _)
  have hmeas : AEStronglyMeasurable (fun X : Fin n → MatE d =>
      ((1 / (2 * n)) * ∑ i, anchorY (X i) ^ 2 + 2 * β) ^ 2) (designMeasure (MatE d) n) := by
    apply Continuous.aestronglyMeasurable
    have : ∀ i : Fin n, Continuous fun X : Fin n → MatE d => anchorY (X i) :=
      fun i => continuous_anchorY.comp (continuous_apply i)
    fun_prop
  have hpt : ∀ X : Fin n → MatE d, ((1 / (2 * n)) * ∑ i, anchorY (X i) ^ 2 + 2 * β) ^ 2 ≤
      (1 / (2 * n)) * ∑ i, anchorY (X i) ^ 4 + 8 * β ^ 2 := by
    intro X
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
      (fun i => anchorY (X i) ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at cs
    set S := ∑ i, anchorY (X i) ^ 2
    set Q := ∑ i, anchorY (X i) ^ 4
    have hQ : ∑ i, (anchorY (X i) ^ 2) ^ 2 = Q := by
      simp only [Q]; congr 1; funext i; ring
    rw [hQ] at cs
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have key : ((1 / (2 * n)) * S) ^ 2 ≤ (1 / (4 * n)) * Q := by
      rw [mul_pow, show (1 / (2 * (n : ℝ))) ^ 2 = 1 / (4 * n) * (1 / n) by field_simp; ring]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn']; linarith
    have e2 : 2 * (1 / (4 * (n : ℝ)) * Q) = 1 / (2 * n) * Q := by field_simp; ring
    nlinarith [sq_nonneg ((1 / (2 * n)) * S - 2 * β)]
  have hdom : Integrable (fun X : Fin n → MatE d => (1 / (2 * n)) * ∑ i, anchorY (X i) ^ 4 + 8 * β ^ 2)
      (designMeasure (MatE d) n) := (hs4.const_mul _).add (integrable_const _)
  have hF2 : Integrable (fun X : Fin n → MatE d =>
      ((1 / (2 * n)) * ∑ i, anchorY (X i) ^ 2 + 2 * β) ^ 2) (designMeasure (MatE d) n) :=
    hdom.mono' hmeas (Filter.Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt X)
  refine ⟨hF, ?_, hF2, ?_⟩
  · rw [integral_add (hs2.const_mul _) (integrable_const _), integral_const_mul,
      integral_finsetSum _ fun i _ => (h2 i).1]
    have e : ∀ i : Fin n, ∫ X, anchorY (X i) ^ 2 ∂designMeasure (MatE d) n = 2 :=
      fun i => ((h2 i).2).trans (integral_anchorY_sq hd)
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul]
    field_simp
  · refine (integral_mono hF2 hdom hpt).trans ?_
    rw [integral_add (hs4.const_mul _) (integrable_const _), integral_const_mul,
      integral_finsetSum _ fun i _ => (h4 i).1]
    have e : ∀ i : Fin n, ∫ X, anchorY (X i) ^ 4 ∂designMeasure (MatE d) n ≤ 12 :=
      fun i => ((h4 i).2).trans_le (integral_anchorY_pow4 hd)
    have hsum : ∑ i : Fin n, ∫ X, anchorY (X i) ^ 4 ∂designMeasure (MatE d) n ≤ n * 12 := by
      calc _ ≤ ∑ _i : Fin n, (12 : ℝ) := Finset.sum_le_sum fun i _ => e i
        _ = n * 12 := by simp
    simp only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul]
    have : 1 / (2 * (n : ℝ)) * ∑ i : Fin n, ∫ X, anchorY (X i) ^ 4 ∂designMeasure (MatE d) n ≤ 6 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
    linarith

/-! ### The value failure bound at a fixed dimension -/

/-- `Φ_W(D, B; β, γ)` of the actual sample on the box. -/
noncomputable def phiWBox (d n : ℕ) (f β γ : ℝ) (v : Fin n → Fin d → ℝ) : ℝ :=
  barrierPhi (boxDomain d (f / 98) (2450 / f)) frobPair frobRidge (boxBarrier (f / 98) (2450 / f))
    (fun i => quadFeature (v i)) β γ

/-- `Φ_G(D, B; β, γ)` of A04's design on the box. -/
noncomputable def phiGBox (d n : ℕ) (f β γ : ℝ) (X : Fin n → MatE d) : ℝ :=
  barrierPhi (boxDomain d (f / 98) (2450 / f)) frobPair frobRidge (boxBarrier (f / 98) (2450 / f))
    (featG X) β γ

theorem lower_value_failure {f β γ ε A V h Mt p : ℝ} (hd : 0 < d) (hn : 0 < n) (hf : 0 < f)
    (hf1 : f < 1) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hε0 : 0 < ε) (hε1 : ε < 1) (hh : 0 < h)
    (hMt : 0 < Mt) (hp : 0 ≤ p)
    (hmean : KSMeanBound (stdGaussianSample d n) (designMeasure (MatE d) n)
      (boxDomain d (f / 98) (2450 / f)) (boxBarrier (f / 98) (2450 / f)) β γ
      (fun v i => quadFeature (v i)) (fun X => featG X) A)
    (hvar : KSVarianceW (stdGaussianSample d n) (boxDomain d (f / 98) (2450 / f))
      (boxBarrier (f / 98) (2450 / f)) β γ (fun v i => quadFeature (v i)) V)
    (hL2 : MemLp (phiWBox d n f β γ) 2 (stdGaussianSample d n))
    (hintG : Integrable (phiGBox d n f β γ) (designMeasure (MatE d) n))
    (hfit : designMeasure (MatE d) n {X | ¬ HasWellConditionedFit d f X} ≤ ENNReal.ofReal p) :
    stdGaussianSample d n {v | ¬ phiVal (features v) β (lowerBox d (f / 98) (2450 / f)) ≤
      1250 * β + (6 + 8 * β ^ 2) / Mt + Mt * p + ε * (1 + 2 * β) +
        γ * (2 * d) * Real.log (1 / ε) + A + h} ≤ ENNReal.ofReal (V / h ^ 2) := by
  set ν := designMeasure (MatE d) n
  set μ := stdGaussianSample d n
  set FG : (Fin n → MatE d) → ℝ := fun X => objF frobPair frobRidge (featG X) β 1 0
  obtain ⟨hFi, hFE, hF2i, hF2E⟩ := anchor_moments (n := n) hd hn β
  set c0 := γ * (2 * d) * Real.log (1 / ε)
  set S := toMeasurable ν {X | ¬ HasWellConditionedFit d f X}
  have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
  have hSν : ν S ≤ ENNReal.ofReal p := by rw [measure_toMeasurable]; exact hfit
  have hSr : (ν S).toReal ≤ p := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSν
    rwa [ENNReal.toReal_ofReal hp] at this
  have hFnn : ∀ X, 0 ≤ FG X := fun X => objF_nonneg hβ frobRidge_nonneg _ _
  -- pointwise bound on the Gaussian barrier value
  have hpt : ∀ X, phiGBox d n f β γ X ≤
      1250 * β + FG X ^ 2 / Mt + Mt * S.indicator (fun _ => (1 : ℝ)) X + ε * FG X + c0 := by
    intro X
    have h1 := barrierPhi_box_le (featG X) hd hf hf1 hβ hγ hε0 hε1
    have hsq : 0 ≤ FG X ^ 2 / Mt := div_nonneg (sq_nonneg _) hMt.le
    by_cases hX : X ∈ S
    · have h2 := ridgePhi_box_le_anchor (featG X) hf hf1 hβ
      have hamgm : FG X ≤ FG X ^ 2 / Mt + Mt := by
        rw [div_add' _ _ _ hMt.ne', le_div_iff₀ hMt]; nlinarith [sq_nonneg (FG X - Mt)]
      rw [Set.indicator_of_mem hX]
      unfold phiGBox
      simp only [FG] at *
      nlinarith
    · have hfit' : HasWellConditionedFit d f X := by
        by_contra hc; exact hX (subset_toMeasurable _ _ hc)
      have h2 := ridgePhi_box_le_of_fit X hd hf hβ hfit'
      rw [Set.indicator_of_notMem hX]
      unfold phiGBox
      simp only [FG] at *
      nlinarith
  -- integrate
  have hint : Integrable (fun X => 1250 * β + FG X ^ 2 / Mt +
      Mt * S.indicator (fun _ => (1 : ℝ)) X + ε * FG X + c0) ν := by
    refine ((((integrable_const _).add (hF2i.div_const _)).add ?_).add (hFi.const_mul _)).add
      (integrable_const _)
    exact ((integrable_const (1 : ℝ)).indicator hSm).const_mul _
  have hEG : ∫ X, phiGBox d n f β γ X ∂ν ≤
      1250 * β + (6 + 8 * β ^ 2) / Mt + Mt * p + ε * (1 + 2 * β) + c0 := by
    have hcomp : ∫ X, (1250 * β + FG X ^ 2 / Mt + Mt * S.indicator (fun _ => (1 : ℝ)) X +
        ε * FG X + c0) ∂ν =
        1250 * β + (∫ X, FG X ^ 2 ∂ν) / Mt + Mt * (ν S).toReal + ε * (∫ X, FG X ∂ν) + c0 := by
      have i1 : Integrable (fun X => 1250 * β + FG X ^ 2 / Mt) ν :=
        (integrable_const _).add (hF2i.div_const _)
      have i2 : Integrable (fun X => Mt * S.indicator (fun _ => (1 : ℝ)) X) ν :=
        ((integrable_const (1 : ℝ)).indicator hSm).const_mul _
      have i3 : Integrable (fun X => ε * FG X) ν := hFi.const_mul _
      have i12 : Integrable (fun X => 1250 * β + FG X ^ 2 / Mt +
          Mt * S.indicator (fun _ => (1 : ℝ)) X) ν := i1.add i2
      have i123 : Integrable (fun X => 1250 * β + FG X ^ 2 / Mt +
          Mt * S.indicator (fun _ => (1 : ℝ)) X + ε * FG X) ν := i12.add i3
      have i0 : Integrable (fun X => FG X ^ 2 / Mt) ν := hF2i.div_const _
      rw [integral_add i123 (integrable_const _), integral_add i12 i3,
        integral_add i1 i2, integral_add (integrable_const _) i0,
        integral_const_mul, integral_const_mul, integral_div, integral_indicator hSm,
        integral_const, integral_const, integral_const]
      simp [Measure.real, measureReal_def]
      exact integral_const_mul _ _
    refine (integral_mono hintG hint hpt).trans ?_
    rw [hcomp]
    have e1 : (∫ X, FG X ^ 2 ∂ν) / Mt ≤ (6 + 8 * β ^ 2) / Mt :=
      div_le_div_of_nonneg_right hF2E hMt.le
    have e2 : Mt * (ν S).toReal ≤ Mt * p := mul_le_mul_of_nonneg_left hSr hMt.le
    have e3 : ε * (∫ X, FG X ∂ν) = ε * (1 + 2 * β) := by rw [hFE]
    linarith
  have hEW : ∫ v, phiWBox d n f β γ v ∂μ ≤ ∫ X, phiGBox d n f β γ X ∂ν + A := by
    have := (abs_le.mp hmean).2
    unfold phiWBox phiGBox
    linarith
  -- Chebyshev
  have hcheb := meas_ge_le_variance_div_sq hL2 hh
  refine le_trans (measure_mono ?_) (hcheb.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right hvar (by positivity))))
  intro v hv
  simp only [Set.mem_ofPred_eq, not_le] at hv ⊢
  have hle := phiVal_le_barrierPhi_box (features v) (a := f / 98) (b := 2450 / f)
    (by linarith) (by rw [lt_div_iff₀ hf]; linarith) hβ hγ (γ := γ)
  have : phiVal (features v) β (lowerBox d (f / 98) (2450 / f)) ≤ phiWBox d n f β γ v := hle
  rw [abs_of_pos (by linarith)]
  linarith

end EllipsoidFitting.TighterWindow
