import Mathlib
import tighter.features_regularity
import tighter.gaussian_design
import tighter.comparison_anchor

/-!
# Feature regularity (F1) for the Gaussian reference features

For a row `x ∼ stdGaussian (MatE d)` of A04's canonical design (`designMeasure`, `featG`), the
Gaussian feature `G = √(2/d) (X + Xᵀ)/2` satisfies, for every `θ`,

`E ⟨G, θ⟩⁴ ≤ 3 ((2/d) ‖θ‖_F²)²`   (`gaussian_feature_F1`),

i.e. KS (18) with `K_feat⁴ = 3`. Also `gaussian_feature_moments`: `E ⟨G, θ⟩ = 0`,
`E ⟨G, θ⟩² = (2/d) ‖(θ + θᵀ)/2‖_F²` (`= frobRidge θ` for symmetric `θ`).
-/

open MeasureTheory ProbabilityTheory Finset Matrix

namespace EllipsoidFitting.TighterWindow

variable {d : ℕ}

/-- One Gaussian feature row `√(2/d) (X + Xᵀ)/2` (so `featG X i = gaussRow (X i)`). -/
noncomputable def gaussRow (x : MatE d) : Mat d := Real.sqrt (2 / d) • symPart (toMat x)

theorem featG_eq_gaussRow {n : ℕ} (X : Fin n → MatE d) (i : Fin n) : featG X i = gaussRow (X i) :=
  rfl

theorem integrable_pow_gaussianReal (j : ℕ) :
    Integrable (fun x : ℝ => x ^ j) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (j : NNReal)).integrable_norm_pow'
  refine h.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  simp [norm_pow]

/-- The pairing as a linear form in the entries. -/
theorem frobPair_gaussRow (x : MatE d) (θ : Mat d) :
    frobPair (gaussRow x) θ =
      ∑ p : Fin d × Fin d, (Real.sqrt (2 / d) * ((1 / 2 : ℝ) • (θ + θᵀ)) p.1 p.2) * x p := by
  rw [Fintype.sum_prod_type]
  simp only [gaussRow, symPart, frobPair_apply, Matrix.smul_apply, Matrix.add_apply,
    transpose_apply, smul_eq_mul, toMat, Matrix.of_apply]
  have : ∑ i, ∑ j, x (j, i) * θ i j = ∑ i, ∑ j, x (i, j) * θ j i := by rw [Finset.sum_comm]
  calc ∑ i, ∑ j, Real.sqrt (2 / d) * (1 / 2 * (x (i, j) + x (j, i))) * θ i j
      = Real.sqrt (2 / d) * (1 / 2) * (∑ i, ∑ j, x (i, j) * θ i j + ∑ i, ∑ j, x (j, i) * θ i j) := by
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
    _ = _ := by
        rw [this]
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

/-- Moments of a Gaussian linear form `∑ cₚ yₚ` under the product measure. -/
theorem linear_gaussian_moments {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ∫ y, (∑ p, c p * y p) ^ 4 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      3 * (∑ p, c p ^ 2) ^ 2 ∧
    ∫ y, (∑ p, c p * y p) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = ∑ p, c p ^ 2 ∧
    ∫ y, (∑ p, c p * y p) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 0 := by
  set P := Measure.pi fun _ : ι => gaussianReal 0 1
  set X : ι → (ι → ℝ) → ℝ := fun p y => c p * y p with hX
  have hind : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1) (X := fun p (x : ℝ) => c p * x)
      (fun p => by fun_prop)
  have hmeas : ∀ p, Measurable (X p) := fun p => by simp only [hX]; fun_prop
  have hmp : ∀ p, MeasurePreserving (Function.eval p) P (gaussianReal 0 1) :=
    fun p => measurePreserving_eval (fun _ : ι => gaussianReal 0 1) p
  have hm : ∀ p (j : ℕ), ∫ y, X p y ^ j ∂P = c p ^ j * ∫ x, x ^ j ∂gaussianReal 0 1 := by
    intro p j
    have e : (fun y : ι → ℝ => X p y ^ j) = fun y => c p ^ j * (fun x : ℝ => x ^ j) (y p) := by
      funext y; simp only [hX]; rw [mul_pow]
    rw [e, integral_const_mul]
    congr 1
    have hf : AEStronglyMeasurable (fun x : ℝ => x ^ j) (gaussianReal 0 1) := by fun_prop
    rw [← (hmp p).map_eq] at hf ⊢
    exact (integral_map (measurable_pi_apply p).aemeasurable hf).symm
  have hpow : ∀ p j, Integrable (fun y => X p y ^ j) P := by
    intro p j
    have e : (fun y : ι → ℝ => X p y ^ j) = fun y => c p ^ j * (fun x : ℝ => x ^ j) (y p) := by
      funext y; simp only [hX]; rw [mul_pow]
    rw [e]
    exact ((hmp p).integrable_comp_of_integrable (integrable_pow_gaussianReal j)).const_mul _
  have e2 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have := integral_sq_pow_gaussian 1; simpa using this
  have e4 : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    have := integral_sq_pow_gaussian 2
    simp only [prod_range_succ, prod_range_zero] at this
    rw [show (fun x : ℝ => x ^ 4) = fun x => (x ^ 2) ^ 2 by funext x; ring, this]; norm_num
  have h1 : ∀ p, ∫ y, X p y ∂P = 0 := by
    intro p
    have := hm p 1
    simp only [pow_one] at this
    rw [this, integral_id_gaussianReal, mul_zero]
  have h2 : ∀ p, ∫ y, X p y ^ 2 ∂P = c p ^ 2 := by intro p; rw [hm p 2, e2, mul_one]
  have h4 : ∀ p, ∫ y, X p y ^ 4 ∂P ≤ 3 * (∫ y, X p y ^ 2 ∂P) ^ 2 := by
    intro p; rw [hm p 4, e4, h2 p]; ring_nf; rfl
  obtain ⟨-, hE1, hE2, hE4⟩ := iIndep_sum_fourth_moment hind hmeas (fun p j _ => hpow p j) h1
    (le_refl (3 : ℝ)) h4 univ
  simp only [h2] at hE2 hE4
  exact ⟨hE4, hE2, hE1⟩

/-- **(F1) for the Gaussian features** (KS (18)): `E ⟨G, θ⟩⁴ ≤ 3 ((2/d) ‖θ‖_F²)²`. -/
theorem gaussian_feature_F1 (θ : Mat d) :
    ∫ x, (frobPair (gaussRow x) θ) ^ 4 ∂stdGaussian (MatE d) ≤
      3 * ((2 / d) * ∑ i, ∑ j, θ i j ^ 2) ^ 2 := by
  set c : Fin d × Fin d → ℝ := fun p => Real.sqrt (2 / d) * ((1 / 2 : ℝ) • (θ + θᵀ)) p.1 p.2
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop)
    (by apply Measurable.aestronglyMeasurable; simp only [frobPair_gaussRow]; fun_prop)]
  simp only [frobPair_gaussRow]
  have h := (linear_gaussian_moments c).1
  refine h.trans ?_
  have hc : ∑ p, c p ^ 2 = (2 / d) * ∑ i, ∑ j, ((1 / 2 : ℝ) • (θ + θᵀ)) i j ^ 2 := by
    simp only [c, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / d)]
    rw [Fintype.sum_prod_type, mul_sum]
    simp only [mul_sum]
  rw [hc]
  have hs := frob_sym_le θ
  have h0 : 0 ≤ ∑ i, ∑ j, ((1 / 2 : ℝ) • (θ + θᵀ)) i j ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hd : (0 : ℝ) ≤ 2 / d := by positivity
  have := mul_le_mul_of_nonneg_left hs hd
  have h00 : 0 ≤ 2 / (d : ℝ) * ∑ i, ∑ j, ((1 / 2 : ℝ) • (θ + θᵀ)) i j ^ 2 := mul_nonneg hd h0
  nlinarith

/-- First and second moments of the Gaussian features. -/
theorem gaussian_feature_moments (θ : Mat d) :
    ∫ x, frobPair (gaussRow x) θ ∂stdGaussian (MatE d) = 0 ∧
    ∫ x, (frobPair (gaussRow x) θ) ^ 2 ∂stdGaussian (MatE d) =
      (2 / d) * ∑ i, ∑ j, ((1 / 2 : ℝ) • (θ + θᵀ)) i j ^ 2 := by
  set c : Fin d × Fin d → ℝ := fun p => Real.sqrt (2 / d) * ((1 / 2 : ℝ) • (θ + θᵀ)) p.1 p.2
  have hc : ∑ p, c p ^ 2 = (2 / d) * ∑ i, ∑ j, ((1 / 2 : ℝ) • (θ + θᵀ)) i j ^ 2 := by
    simp only [c, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / d)]
    rw [Fintype.sum_prod_type, mul_sum]
    simp only [mul_sum]
  obtain ⟨-, m2, m1⟩ := linear_gaussian_moments c
  constructor
  · rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop)
      (by apply Measurable.aestronglyMeasurable; simp only [frobPair_gaussRow]; fun_prop)]
    simp only [frobPair_gaussRow]; exact m1
  · rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop)
      (by apply Measurable.aestronglyMeasurable; simp only [frobPair_gaussRow]; fun_prop)]
    simp only [frobPair_gaussRow]; rw [m2, hc]

/-! ### Integrability of the Gaussian barrier objective (for A04's expectation gap) -/

theorem integrable_frobPair_gaussRow_sq (θ : Mat d) :
    Integrable (fun x => (frobPair (gaussRow x) θ) ^ 2) (stdGaussian (MatE d)) := by
  set c : Fin d × Fin d → ℝ := fun p => Real.sqrt (2 / d) * ((1 / 2 : ℝ) • (θ + θᵀ)) p.1 p.2
  rw [← map_pi_eq_stdGaussian, integrable_map_measure
    (by apply Measurable.aestronglyMeasurable; simp only [frobPair_gaussRow]; fun_prop)
    (by fun_prop)]
  have hco : ∀ p : Fin d × Fin d, MemLp (fun y : Fin d × Fin d → ℝ => y p) 2
      (Measure.pi fun _ : Fin d × Fin d => gaussianReal 0 1) := fun p =>
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d × Fin d => gaussianReal 0 1) p)
  have hL : MemLp (fun y : Fin d × Fin d → ℝ => ∑ p, c p * y p) 2
      (Measure.pi fun _ : Fin d × Fin d => gaussianReal 0 1) :=
    memLp_finsetSum _ fun p _ => (hco p).const_mul _
  have := hL.integrable_sq
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply, frobPair_gaussRow]
  rfl

theorem continuous_gaussRow : Continuous (gaussRow : MatE d → Mat d) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [gaussRow, symPart, Matrix.smul_apply, Matrix.add_apply, transpose_apply, toMat,
    Matrix.of_apply, smul_eq_mul]
  have h1 : Continuous fun x : MatE d => x (i, j) := PiLp.continuous_apply 2 _ (i, j)
  have h2 : Continuous fun x : MatE d => x (j, i) := PiLp.continuous_apply 2 _ (j, i)
  exact continuous_const.mul (continuous_const.mul (h1.add h2))

/-- The Gaussian barrier integrand. -/
noncomputable def gaussIntegrand {n : ℕ} (β γ : ℝ) (X : Fin n → MatE d) (p : traceDomain d × ℝ) :
    ℝ :=
  objF frobPair frobRidge (featG X) β p.1 p.2 + γ * logDetBarrier (p.1 : SqMat d)

theorem measurable_barrierPhi_featG {n : ℕ} {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    Measurable fun X : Fin n → MatE d =>
      barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier (featG X) β γ := by
  have hne0 : Nonempty (traceDomain d × ℝ) := ⟨(⟨1, one_mem_traceDomain⟩, 0)⟩
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (traceDomain d × ℝ)
  have : Nonempty S := by
    obtain ⟨s, hs⟩ := hSd.nonempty
    exact ⟨⟨s, hs⟩⟩
  have hcount : Countable S := hSc.to_subtype
  have hpar : ∀ X : Fin n → MatE d, Continuous (gaussIntegrand β γ X) := by
    intro X
    have hB : Continuous fun p : traceDomain d × ℝ => logDetBarrier (p.1 : SqMat d) :=
      (continuousOn_iff_continuous_domRestrict.1 continuousOn_logDetBarrier).comp continuous_fst
    have hθ : Continuous fun p : traceDomain d × ℝ => (p.1 : SqMat d) :=
      continuous_subtype_val.comp continuous_fst
    have hs : Continuous fun p : traceDomain d × ℝ =>
        ∑ i, (p.2 - frobPair (featG X i) (p.1 : SqMat d)) ^ 2 :=
      continuous_finsetSum _ fun i _ =>
        (continuous_snd.sub ((continuous_frobPair_right _).comp hθ)).pow 2
    show Continuous fun p : traceDomain d × ℝ =>
      (1 / (2 * (n : ℝ))) * ∑ i, (p.2 - frobPair (featG X i) (p.1 : SqMat d)) ^ 2 +
        β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * logDetBarrier (p.1 : SqMat d)
    exact ((continuous_const.mul hs).add (continuous_const.mul
      ((continuous_frobRidge.comp hθ).add (continuous_snd.pow 2)))).add (continuous_const.mul hB)
  have hsam : ∀ p : traceDomain d × ℝ, Continuous fun X : Fin n → MatE d => gaussIntegrand β γ X p := by
    intro p
    have hs : Continuous fun X : Fin n → MatE d =>
        ∑ i, (p.2 - frobPair (featG X i) (p.1 : SqMat d)) ^ 2 :=
      continuous_finsetSum _ fun i _ => (continuous_const.sub ((continuous_frobPair_left _).comp
        (continuous_gaussRow.comp (continuous_apply i)))).pow 2
    show Continuous fun X : Fin n → MatE d =>
      (1 / (2 * (n : ℝ))) * ∑ i, (p.2 - frobPair (featG X i) (p.1 : SqMat d)) ^ 2 +
        β * (frobRidge (p.1 : SqMat d) + p.2 ^ 2) + γ * logDetBarrier (p.1 : SqMat d)
    exact ((continuous_const.mul hs).add continuous_const).add continuous_const
  have heq : (fun X : Fin n → MatE d =>
      barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier (featG X) β γ) =
      fun X => ⨅ s : S, gaussIntegrand β γ X s := by
    funext X
    exact iInf_eq_iInf_dense (hpar X)
      (bddBelow_barrier hβ hγ frobRidge_nonneg (fun R hR => logDetBarrier_nonneg hR)) hSd
  rw [heq]
  exact Measurable.iInf fun s => (hsam s.1).measurable

/-- `Φ_G(R_d°, B₊; β, γ)` is integrable under A04's design (discharges the integrability
hypothesis of `gap_barrier_expectation_conditional`). -/
theorem integrable_barrierPhi_featG (hd : 0 < d) {n : ℕ} {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    Integrable (fun X => barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier
      (featG X) β γ) (designMeasure (MatE d) n) := by
  have hmp : ∀ i : Fin n, MeasurePreserving (Function.eval i) (designMeasure (MatE d) n)
      (stdGaussian (MatE d)) := fun i =>
    measurePreserving_eval (fun _ : Fin n => stdGaussian (MatE d)) i
  have hbound : Integrable (fun X : Fin n → MatE d =>
      (1 / (2 * (n : ℝ))) * ∑ i, (frobPair (gaussRow (X i)) 1) ^ 2 + 2 * β)
      (designMeasure (MatE d) n) :=
    ((integrable_finsetSum _ fun i _ =>
      (hmp i).integrable_comp_of_integrable (integrable_frobPair_gaussRow_sq 1)).const_mul _).add
      (integrable_const _)
  refine hbound.mono' (measurable_barrierPhi_featG hβ hγ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun X => ?_)
  have h0 : 0 ≤ barrierPhi (traceDomain d) frobPair frobRidge logDetBarrier (featG X) β γ := by
    have : Nonempty (traceDomain d × ℝ) := ⟨(⟨1, one_mem_traceDomain⟩, 0)⟩
    unfold barrierPhi
    exact le_ciInf fun p => add_nonneg (objF_nonneg hβ frobRidge_nonneg _ _)
      (mul_nonneg hγ (logDetBarrier_nonneg p.1.2))
  have h1 := barrierPhi_le (pair := frobPair) (Z := featG X) hβ hγ frobRidge_nonneg
    (fun R hR => logDetBarrier_nonneg hR) one_mem_traceDomain 0
  rw [logDetBarrier_one, mul_zero, add_zero] at h1
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  refine h1.trans (le_of_eq ?_)
  unfold objF
  rw [frobRidge_one hd]
  simp [featG_eq_gaussRow]; ring

end EllipsoidFitting.TighterWindow
