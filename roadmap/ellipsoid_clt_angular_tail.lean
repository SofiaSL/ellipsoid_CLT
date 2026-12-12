import roadmap.ellipsoid_clt_models
import roadmap.ellipsoid_clt_net
import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration of the one-leg angular block

Clipping the radial scale gives a Gaussian mixture with uniformly bounded variance
in every unit direction. Independent rows then give a two-sided tail for their sum.
For a single Gaussian angle, a volumetric net controls the operator norm of its
projection onto an arbitrary traceless symmetric subspace.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal

namespace EllipsoidFitting.CriticalCLT

private theorem subgaussian_random_scale {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : Ω → ℝ} {X : Ξ → ℝ} {v : ℝ≥0} (hc : Measurable c) (hX : Measurable X)
    (hbound : ∀ x, |c x| ≤ 3) (hv : v ≤ 1) (hlaw : HasLaw X (gaussianReal 0 v) ν) :
    HasSubgaussianMGF (fun p : Ω × Ξ => c p.1 * X p.2) 9 (μ.prod ν) := by
  have hG (s : ℝ) : Integrable (fun y => Real.exp (s * X y)) ν := by
    simpa [Function.comp_def] using
      hlaw.integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := v) s)
  have hval (t : ℝ) (x : Ω) : (∫ y, Real.exp (t * (c x * X y)) ∂ν) =
      Real.exp ((v : ℝ) * (t*c x)^2 / 2) := by
    simpa [mgf, mul_assoc] using mgf_gaussianReal hlaw (t*c x)
  have hup (t : ℝ) (x : Ω) : Real.exp ((v : ℝ) * (t*c x)^2 / 2) ≤
      Real.exp (9*t^2/2) := by
    apply Real.exp_le_exp.mpr
    have hsq := sq_le_sq' (abs_le.mp (hbound x)).1 (abs_le.mp (hbound x)).2
    have h₁ : (v : ℝ) * (t*c x)^2 ≤ (t*c x)^2 :=
      mul_le_of_le_one_left (sq_nonneg _) (show (v : ℝ) ≤ 1 from hv)
    rw [mul_pow] at h₁ ⊢
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg t)]
  have hint (t : ℝ) : Integrable (fun p : Ω × Ξ => Real.exp (t*(c p.1*X p.2))) (μ.prod ν) := by
    rw [integrable_prod_iff (by fun_prop)]
    constructor
    · exact ae_of_all _ fun x => by simpa [mul_assoc] using hG (t*c x)
    · simp only [Real.norm_eq_abs, Real.abs_exp, hval]
      exact (integrable_const (Real.exp (9*t^2/2))).mono' (by fun_prop)
        (ae_of_all _ fun x => by simpa using hup t x)
  refine ⟨hint, fun t => ?_⟩
  rw [mgf, integral_prod _ (hint t)]
  simp_rw [hval]
  simpa using integral_mono_of_nonneg (μ := μ) (f := fun x => Real.exp ((v:ℝ)*(t*c x)^2/2))
    (ae_of_all _ fun _ => (Real.exp_pos _).le) (integrable_const (Real.exp (9*t^2/2)))
    (ae_of_all _ (hup t))

/-- Angular multiplier, truncated only when the two squared lengths are atypically large. -/
def clippedAngularScale (d : ℕ) (r s : ℝ) : ℝ :=
  Real.sqrt 2 * min 2 (oneLegScale d r s)

private theorem clippedScale_abs_le (d : ℕ) (r s : ℝ) : |clippedAngularScale d r s| ≤ 3 := by
  have h : 0 ≤ oneLegScale d r s := by unfold oneLegScale; positivity
  rw [clippedAngularScale, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_min (by norm_num) h))]
  have h' := mul_le_mul_of_nonneg_left (min_le_left 2 (oneLegScale d r s)) (Real.sqrt_nonneg 2)
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

private theorem scaled_probe_subgaussian {d : ℕ} (scale : ℝ → ℝ → ℝ)
    (hscale : Measurable (fun p : ℝ × ℝ => scale p.1 p.2)) (hbound : ∀ r s, |scale r s| ≤ 3) (A : Mat d) (hs : A.IsSymm) (ht : A.trace = 0)
    (hv : frobInner A A ≤ 1) :
    HasSubgaussianMGF (fun z : RowNoise d => scale (radiusSq z.1) (radiusSq z.2.1) *
      frobInner (tracelessGaussian z.2.2) A) 9 (rowNoiseLaw d) := by
  let γ := standardPointLaw d
  let ν := Measure.pi fun _ : Fin d => γ
  let c := fun p : (Fin d → ℝ) × (Fin d → ℝ) => scale (radiusSq p.1) (radiusSq p.2)
  let X := fun a : Fin d → Fin d → ℝ => frobInner (tracelessGaussian a) A
  have hX : Measurable X := by
    have h₁ : Continuous (fun a : Fin d → Fin d → ℝ => tracelessGaussian a) := by
      fun_prop [tracelessGaussian, canonicalGaussian]
    have h₂ : Continuous (fun M : Mat d => frobInner M A) := by
      simp only [frobInner_eq_sum]
      fun_prop
    exact (h₂.comp h₁).measurable
  let e := fun z : RowNoise d => ((z.1,z.2.1),z.2.2)
  have he : MeasurePreserving e (rowNoiseLaw d) ((γ.prod γ).prod ν) :=
    (measurePreserving_prodAssoc γ γ ν).symm
  have hproj : MeasurePreserving (fun z : RowNoise d => z.2.2) (rowNoiseLaw d) ν :=
    (measurePreserving_snd (μ := γ.prod γ) (ν := ν)).comp he
  have hlaw : HasLaw X (gaussianReal 0 ⟨frobInner A A, frobInner_self_nonneg A⟩) ν := by
    refine ⟨hX.aemeasurable, ?_⟩
    rw [← hproj.map_eq, Measure.map_map hX hproj.measurable]
    exact tracelessGaussian_probe_law A hs ht
  have h := subgaussian_random_scale (c := c) (μ := γ.prod γ) (by
    exact hscale.comp (f := fun p : (Fin d → ℝ) × (Fin d → ℝ) => (radiusSq p.1, radiusSq p.2)) (by fun_prop [radiusSq])) hX
    (fun _ => hbound _ _) (show (⟨frobInner A A, _⟩ : ℝ≥0) ≤ 1 from hv) hlaw
  rw [← he.map_eq] at h
  exact HasSubgaussianMGF.of_map (Y := e) (X := fun p => c p.1 * X p.2) he.measurable.aemeasurable h

/-- Angular block with an arbitrary radial multiplier on the selected rows. -/
def scaledAngularBlock {d m : ℕ} (scale : ℝ → ℝ → ℝ) (S : Finset (Fin m)) (z : Fin m → RowNoise d) : Mat d :=
  ∑ i ∈ S, scale (radiusSq (z i).1) (radiusSq (z i).2.1) •
    tracelessGaussian (z i).2.2

private theorem probe_subgaussian_unit {d : ℕ} (scale : ℝ → ℝ → ℝ)
    (hscale : Measurable (fun p : ℝ × ℝ => scale p.1 p.2)) (hbound : ∀ r s, |scale r s| ≤ 3) (hd : 0 < d) (u : Fin d → ℝ)
    (hu : Roadmap.enorm u = 1) : HasSubgaussianMGF
      (fun z : RowNoise d => scale (radiusSq z.1) (radiusSq z.2.1) *
        Roadmap.qf (tracelessGaussian z.2.2) u) 9 (rowNoiseLaw d) := by
  let P := vecMulVec u u
  let A := P - (d : ℝ)⁻¹ • (1 : Mat d)
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn : ∑ j, u j ^ 2 = 1 := by
    change Graph.RadialGaussianStein.sqRadius u = 1
    simp [Roadmap.sqn_eq, hu]
  have htr : P.trace = 1 := by simpa [P, Matrix.trace_vecMulVec, dotProduct, sq] using hn
  have hA : A.IsSymm := by
    change Aᵀ = A
    simp [A, P]
  have ht : A.trace = 0 := by simp [A, Matrix.trace_sub, Matrix.trace_smul, htr, hd']
  have hPP : frobInner P P = 1 := by
    rw [frobInner_eq_sum]
    simp only [P, Matrix.vecMulVec_apply]
    have hmul (i j : Fin d) : u i * u j * (u i * u j) = u i^2*u j^2 := by ring
    simp_rw [hmul, ← Finset.mul_sum, hn, mul_one]
    exact hn
  have hinner (M : Mat d) : frobInner M A = frobInner M P - (d:ℝ)⁻¹ * M.trace := by
    change frobInner M (P - (d:ℝ)⁻¹ • 1) = _
    rw [frobInner_sub_right, frobInner_comm M (_ • _), frobInner_smul_left, frobInner_one_left]
  have hv : frobInner A A ≤ 1 := by
    rw [hinner, ht, mul_zero, sub_zero, frobInner_comm A P, hinner, hPP, htr]
    simp
  have h := scaled_probe_subgaussian scale hscale hbound A hA ht hv
  refine h.congr (ae_of_all _ fun z => ?_)
  have hz : (tracelessGaussian z.2.2).trace = 0 := by
    simp [tracelessGaussian, Matrix.trace_sub, Matrix.trace_smul, div_mul_cancel₀ _ hd']
  change _ * frobInner (tracelessGaussian z.2.2) A = _ * Roadmap.qf (tracelessGaussian z.2.2) u
  congr 1
  rw [hinner, hz, mul_zero, sub_zero, frobInner_eq_sum]
  simp only [P, Matrix.vecMulVec_apply, Roadmap.qf, Roadmap.bf]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

private theorem qf_scaledAngularBlock {d m : ℕ} (scale : ℝ → ℝ → ℝ) (S : Finset (Fin m))
    (z : Fin m → RowNoise d) (u : Fin d → ℝ) :
    Roadmap.qf (scaledAngularBlock scale S z) u =
      ∑ i ∈ S, scale (radiusSq (z i).1) (radiusSq (z i).2.1) *
        Roadmap.qf (tracelessGaussian (z i).2.2) u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [scaledAngularBlock, Roadmap.qf, Roadmap.bf]
  | @insert i S hi ih =>
    simp only [scaledAngularBlock, Finset.sum_insert hi, Roadmap.qf, Roadmap.bf] at ih ⊢
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring

private theorem scaledBlock_subgaussian {d m : ℕ} (scale : ℝ → ℝ → ℝ)
    (hscale : Measurable (fun p : ℝ × ℝ => scale p.1 p.2)) (hbound : ∀ r s, |scale r s| ≤ 3) (hd : 0 < d) (S : Finset (Fin m))
    (u : Fin d → ℝ) (hu : Roadmap.enorm u = 1) :
    HasSubgaussianMGF (fun z => Roadmap.qf (scaledAngularBlock scale S z) u)
      (∑ _i ∈ S, (9 : ℝ≥0)) (noiseLaw d m) := by
  let f := fun z : RowNoise d => scale (radiusSq z.1) (radiusSq z.2.1) *
    Roadmap.qf (tracelessGaussian z.2.2) u
  have hrow : HasSubgaussianMGF f 9 (rowNoiseLaw d) := probe_subgaussian_unit scale hscale hbound hd u hu
  have hi : iIndepFun (fun (i : Fin m) (z : Fin m → RowNoise d) => f (z i)) (noiseLaw d m) :=
    iIndepFun_pi fun _ => hrow.aemeasurable
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun (c := fun _ => 9) (s := S) hi
    (fun i _ => by
      have hp := measurePreserving_eval (fun _ : Fin m => rowNoiseLaw d) i
      exact HasSubgaussianMGF.of_map (X := f) (Y := Function.eval i) hp.measurable.aemeasurable
        (hp.map_eq.symm ▸ hrow))
  exact hsum.congr (ae_of_all _ fun z => (qf_scaledAngularBlock scale S z u).symm)

private theorem subgaussian_abs_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {v : ℝ≥0} (hX : HasSubgaussianMGF X v μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {z | t ≤ |X z|} ≤ 2 * Real.exp (-t^2/(2*v)) := by
  calc
    _ ≤ μ.real ({z | t ≤ X z} ∪ {z | t ≤ -X z}) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro z hz
      change t ≤ |X z| at hz
      change t ≤ X z ∨ t ≤ -X z
      rcases le_abs'.mp hz with h | h
      · right; linarith
      · exact Or.inl h
    _ ≤ _ := (measureReal_union_le _ _).trans
      ((add_le_add (hX.measure_ge_le ht) (hX.neg.measure_ge_le ht)).trans_eq (by ring))

private theorem block_exponent_le {m n : ℕ} {S : Finset (Fin m)}
    (hne : S.Nonempty) (hS : S.card ≤ n) :
    -((n:ℝ)/32)^2 / (2 * ((∑ _i ∈ S, (9 : ℝ≥0)) : ℝ)) ≤ -(n:ℝ)/18432 := by
  simp only [Finset.sum_const, nsmul_eq_mul, NNReal.coe_ofNat]
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hsc : (S.card:ℝ) ≤ n := by exact_mod_cast hS
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hsc (Nat.cast_nonneg n)]

/-- Uniform quadratic-form tail for any bounded measurable radial multiplier. -/
theorem scaledAngularBlock_tail {d m : ℕ} (scale : ℝ → ℝ → ℝ)
    (hscale : Measurable (fun p : ℝ × ℝ => scale p.1 p.2)) (hbound : ∀ r s, |scale r s| ≤ 3) (hd : 0 < d) (S : Finset (Fin m))
    {n : ℕ} (hn : 0 < n) (hS : S.card ≤ n) :
    (noiseLaw d m).real {z | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧
      (n : ℝ)/8 < |Roadmap.qf (scaledAngularBlock scale S z) u|} ≤
    ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ)^d * (2 * Real.exp (-(n:ℝ)/18432)) := by
  classical
  by_cases hne : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    have hp : 0 ≤ (n:ℝ)/8 := by positivity
    simpa [scaledAngularBlock, Roadmap.qf, Roadmap.bf, not_lt_of_ge hp] using
      (show (0:ℝ) ≤ ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ)^d * (2 * Real.exp (-(n:ℝ)/18432)) by positivity)
  have hsym (z : Fin m → RowNoise d) (a b : Fin d) :
      scaledAngularBlock scale S z a b = scaledAngularBlock scale S z b a := by
    simp only [scaledAngularBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _
    congr 1
    simp only [tracelessGaussian, canonicalGaussian, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hab : a = b
    · subst b; rfl
    · simp [hab, Ne.symm hab, add_comm]
  rw [show (n:ℝ)/8 = 4*((n:ℝ)/32) by ring]
  apply measureReal_sphere_qf_tail_le_of_unit (noiseLaw d m) hd (scaledAngularBlock scale S) hsym
    (by positivity) (by positivity)
  intro u hu
  exact (subgaussian_abs_tail (scaledBlock_subgaussian scale hscale hbound hd S u hu)
    (t := (n:ℝ)/32) (by positivity)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by simpa only [NNReal.coe_sum] using block_exponent_le hne hS)) (by norm_num))

/-- Sum of the clipped one-leg angular measurements over the selected rows. -/
def clippedAngularBlock {d m : ℕ} (S : Finset (Fin m)) (z : Fin m → RowNoise d) : Mat d :=
  scaledAngularBlock (clippedAngularScale d) S z

/-- Uniform quadratic-form tail for the clipped one-leg angular block. -/
theorem clippedAngularBlock_tail {d m : ℕ} (hd : 0 < d) (S : Finset (Fin m))
    {n : ℕ} (hn : 0 < n) (hS : S.card ≤ n) :
    (noiseLaw d m).real {z | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧
      (n : ℝ)/8 < |Roadmap.qf (clippedAngularBlock S z) u|} ≤
    ((2 * ⌈2 * Real.sqrt d⌉₊ + 1 : ℕ) : ℝ)^d * (2 * Real.exp (-(n:ℝ)/18432)) :=
  scaledAngularBlock_tail (clippedAngularScale d) (by
    dsimp [clippedAngularScale, oneLegScale]; fun_prop) (clippedScale_abs_le d) hd S hn hS

/-- The traceless Gaussian has variance proxy one on each traceless symmetric probe
of squared Frobenius norm at most one. -/
theorem tracelessGaussian_probe_subgaussian {d : ℕ} (A : Mat d) (hs : A.IsSymm)
    (ht : A.trace = 0) (hv : frobInner A A ≤ 1) :
    HasSubgaussianMGF (fun z : RowNoise d => frobInner (tracelessGaussian z.2.2) A)
      1 (rowNoiseLaw d) := by
  let v : ℝ≥0 := ⟨frobInner A A, frobInner_self_nonneg A⟩
  have hlaw : HasLaw (fun z : RowNoise d => frobInner (tracelessGaussian z.2.2) A)
      (gaussianReal 0 v) (rowNoiseLaw d) := by
    refine ⟨?_, tracelessGaussian_probe_law A hs ht⟩
    have h₁ : Continuous (fun a : Fin d → Fin d → ℝ => tracelessGaussian a) := by
      fun_prop [tracelessGaussian, canonicalGaussian]
    have h₂ : Continuous (fun M : Mat d => frobInner M A) := by
      simp only [frobInner_eq_sum]
      fun_prop
    exact ((h₂.comp h₁).comp (continuous_snd.comp continuous_snd)).measurable.aemeasurable
  constructor
  · intro t
    exact hlaw.integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := v) t)
  · intro t
    rw [mgf_gaussianReal hlaw]
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
    exact Real.exp_le_exp.mpr (by
      gcongr
      exact mul_le_of_le_one_left (sq_nonneg t) hv)

/-- A symmetric witness of Frobenius norm at most `v` has a two-sided Gaussian
pairing tail at scale `v`. Only its traceless part contributes. -/
theorem tracelessGaussian_pair_abs_tail {d : ℕ} (hd : 0 < d) (A : Mat d) (hs : A.IsSymm)
    {v t : ℝ} (hv : 0 < v) (hA : frobInner A A ≤ v^2) (ht : 0 ≤ t) :
    (rowNoiseLaw d).real {z | t * v ≤ |frobInner (tracelessGaussian z.2.2) A|} ≤
      2 * Real.exp (-t^2/2) := by
  let C := A - (A.trace / d) • (1 : Mat d)
  let B := v⁻¹ • C
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hC : C.trace = 0 := by
    simp [C, Matrix.trace_sub, Matrix.trace_smul, hd'.ne']
  have hinner (H : Mat d) : frobInner H C = frobInner H A - (A.trace / d) * H.trace := by
    dsimp only [C]
    rw [frobInner_sub_right, frobInner_comm H (_ • _), frobInner_smul_left, frobInner_one_left]
  have hCC : frobInner C C ≤ v^2 := by
    rw [hinner, hC, mul_zero, sub_zero, frobInner_comm C A, hinner]
    exact (sub_le_self _ (by rw [div_mul_eq_mul_div, ← sq]; positivity)).trans hA
  have hscale (H : Mat d) : frobInner H B = v⁻¹ * frobInner H C := by
    dsimp only [B]
    rw [frobInner_comm H, frobInner_smul_left, frobInner_comm C H]
  have hB : B.IsSymm := by
    change (v⁻¹ • C)ᵀ = _
    simp only [B, C, Matrix.transpose_smul, Matrix.transpose_sub, hs.eq, Matrix.transpose_one]
  have hBtr : B.trace = 0 := by simp [B, Matrix.trace_smul, hC]
  have hBB : frobInner B B ≤ 1 := by
    rw [hscale, show frobInner B C = v⁻¹ * frobInner C C from frobInner_smul_left _ _ _]
    calc
      _ ≤ v⁻¹ * (v⁻¹ * v^2) := by gcongr
      _ = _ := by field_simp
  have htest (z : RowNoise d) : frobInner (tracelessGaussian z.2.2) B =
      v⁻¹ * frobInner (tracelessGaussian z.2.2) A := by
    have hz : (tracelessGaussian z.2.2).trace = 0 := by
      simp [tracelessGaussian, Matrix.trace_sub, Matrix.trace_smul, hd'.ne']
    rw [hscale, hinner, hz, mul_zero, sub_zero]
  apply (measureReal_mono (μ := rowNoiseLaw d)
    (s₂ := {z : RowNoise d | t ≤ |frobInner (tracelessGaussian z.2.2) B|}) ?_
    (measure_ne_top _ _)).trans
  · simpa using subgaussian_abs_tail (tracelessGaussian_probe_subgaussian B hB hBtr hBB) ht
  · intro z hz
    change t ≤ |frobInner (tracelessGaussian z.2.2) B|
    rw [htest, abs_mul, abs_of_pos (inv_pos.mpr hv), ← div_eq_inv_mul, le_div_iff₀ hv]
    exact hz

/-- Operator tail for a Frobenius projection of the traceless Gaussian, including
its compression to a smaller block. The hypotheses give the adjoint on symmetric
probes and its Frobenius contraction, as for an orthogonal projection. -/
theorem projectedTracelessGaussian_sphere_tail {d r : ℕ} (hr : 0 < r)
    (P : Mat d → Mat r) (Q : Mat r → Mat d) (hs : ∀ H, (P H).IsSymm)
    (hadj : ∀ H B, frobInner (P H) B = frobInner H (Q B))
    (hQ : ∀ B : Mat r, B.IsSymm → (Q B).IsSymm ∧ (Q B).trace = 0 ∧
      frobInner (Q B) (Q B) ≤ frobInner B B) {t : ℝ} (ht : 0 ≤ t) :
    (rowNoiseLaw d).real {z | ∃ u : Fin r → ℝ, Roadmap.enorm u = 1 ∧
      3 * t < |Roadmap.qf (P (tracelessGaussian z.2.2)) u|} ≤
        (9 : ℝ)^r * (2 * Real.exp (-t^2/2)) := by
  apply measureReal_sphere_qf_tail_le_volumetric (rowNoiseLaw d) hr
    (fun z => P (tracelessGaussian z.2.2)) (fun z i j => (hs _).apply j i) ht (by positivity)
  intro u hu
  let B := vecMulVec u u
  have hB : B.IsSymm := Matrix.transpose_vecMulVec u u
  obtain ⟨h₁, h₂, h₃⟩ := hQ B hB
  have hn : ∑ i, u i ^ 2 = 1 := by
    change Graph.RadialGaussianStein.sqRadius u = 1
    rw [Roadmap.sqn_eq, hu, one_pow]
  have hBB : frobInner B B = 1 := by
    rw [frobInner_eq_sum]
    simp only [B, Matrix.vecMulVec_apply]
    simp_rw [show ∀ i j, u i * u j * (u i * u j) = u i^2 * u j^2 by intros; ring,
      ← Finset.mul_sum, hn, mul_one]
    exact hn
  have heq (H : Mat d) : Roadmap.qf (P H) u = frobInner H (Q B) := by
    rw [← hadj, frobInner_eq_sum]
    simp only [B, Matrix.vecMulVec_apply, Roadmap.qf, Roadmap.bf]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  simp_rw [heq]
  simpa using subgaussian_abs_tail
    (tracelessGaussian_probe_subgaussian (Q B) h₁ h₂ (h₃.trans_eq hBB)) ht

/-- Frobenius projection onto the span of a finite orthonormal matrix family. -/
def frobBasisProjection {d h : ℕ} (E : Fin h → Mat d) (A : Mat d) : Mat d :=
  ∑ j, frobInner A (E j) • E j

theorem frobBasisProjection_inner {d h : ℕ} (E : Fin h → Mat d) (A B : Mat d) :
    frobInner (frobBasisProjection E A) B =
      ∑ j, frobInner A (E j) * frobInner (E j) B := by
  calc
    _ = ∑ j, frobInner (frobInner A (E j) • E j) B := by
      simp only [frobBasisProjection, frobInner, Matrix.transpose_sum, Matrix.sum_mul, Matrix.trace_sum]
    _ = _ := by simp only [frobInner_smul_left]

theorem frobBasisProjection_self_adjoint {d h : ℕ} (E : Fin h → Mat d) (A B : Mat d) :
    frobInner (frobBasisProjection E A) B = frobInner A (frobBasisProjection E B) := by
  rw [frobInner_comm A, frobBasisProjection_inner, frobBasisProjection_inner]
  apply Finset.sum_congr rfl; intro j _
  rw [frobInner_comm (E j) B, frobInner_comm (E j) A, mul_comm]

theorem frobBasisProjection_coord {d h : ℕ} (E : Fin h → Mat d)
    (ho : ∀ i j, frobInner (E i) (E j) = if i = j then 1 else 0)
    (A : Mat d) (j : Fin h) : frobInner (frobBasisProjection E A) (E j) = frobInner A (E j) := by
  simp [frobBasisProjection_inner, ho]

/-- The squared projected norm is the sum of squares of the orthonormal coordinates. -/
theorem frobBasisProjection_normSq {d h : ℕ} (E : Fin h → Mat d)
    (ho : ∀ i j, frobInner (E i) (E j) = if i = j then 1 else 0)
    (A : Mat d) : frobInner (frobBasisProjection E A) (frobBasisProjection E A) =
      ∑ j, (frobInner A (E j))^2 := by
  rw [frobBasisProjection_inner]
  simp only [frobInner_comm (E _) (frobBasisProjection E A), frobBasisProjection_coord E ho, sq]

theorem frobBasisProjection_contract {d h : ℕ} (E : Fin h → Mat d)
    (ho : ∀ i j, frobInner (E i) (E j) = if i = j then 1 else 0)
    (A : Mat d) : frobInner (frobBasisProjection E A) (frobBasisProjection E A) ≤
      frobInner A A := by
  let P := frobBasisProjection E A
  have he : frobInner P P = frobInner A P := by
    change frobInner P (frobBasisProjection E A) = _
    rw [← frobBasisProjection_self_adjoint]
    change frobInner (frobBasisProjection E P) A = frobInner A (frobBasisProjection E A)
    rw [frobInner_comm A, frobBasisProjection_inner, frobBasisProjection_inner]
    simp only [P, frobBasisProjection_coord E ho]
  have hnon := frobInner_self_nonneg (A - P)
  rw [frobInner_sub_right, frobInner_comm (A-P) A, frobInner_sub_right,
    frobInner_comm (A-P) P, frobInner_sub_right, frobInner_comm P A, he] at hnon
  change frobInner P P ≤ _
  linarith

theorem frobBasisProjection_isSymm {d h : ℕ} (E : Fin h → Mat d)
    (hs : ∀ i, (E i).IsSymm) (A : Mat d) : (frobBasisProjection E A).IsSymm := by
  change (∑ i, frobInner A (E i) • E i)ᵀ = _
  simp only [frobBasisProjection, Matrix.transpose_sum, Matrix.transpose_smul, fun i => (hs i).eq]

theorem frobBasisProjection_trace_eq_zero {d h : ℕ} (E : Fin h → Mat d)
    (ht : ∀ i, (E i).trace = 0) (A : Mat d) : (frobBasisProjection E A).trace = 0 := by
  simp [frobBasisProjection, Matrix.trace_sum, Matrix.trace_smul, ht]

/-- Uniform quadratic-form tail for the Gaussian projected onto the span of any
fixed orthonormal family of traceless symmetric matrices. -/
theorem frobBasisProjection_tracelessGaussian_tail {d h : ℕ} (hd : 0 < d)
    (E : Fin h → Mat d) (hs : ∀ i, (E i).IsSymm) (htr : ∀ i, (E i).trace = 0)
    (ho : ∀ i j, frobInner (E i) (E j) = if i = j then 1 else 0) {t : ℝ} (ht : 0 ≤ t) :
    (rowNoiseLaw d).real {z | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧
      3 * t < |Roadmap.qf (frobBasisProjection E (tracelessGaussian z.2.2)) u|} ≤
        (9 : ℝ)^d * (2 * Real.exp (-t^2/2)) := by
  apply projectedTracelessGaussian_sphere_tail hd _ (frobBasisProjection E)
    (frobBasisProjection_isSymm E hs) (frobBasisProjection_self_adjoint E) _ ht
  intro B _
  exact ⟨frobBasisProjection_isSymm E hs B, frobBasisProjection_trace_eq_zero E htr B,
    frobBasisProjection_contract E ho B⟩

/-- At operator threshold twelve times the square root of the ambient dimension,
the failure probability is exponentially small, uniformly in the projected subspace. -/
theorem frobBasisProjection_tracelessGaussian_sqrt_tail {d h : ℕ} (hd : 0 < d)
    (E : Fin h → Mat d) (hs : ∀ i, (E i).IsSymm) (htr : ∀ i, (E i).trace = 0)
    (ho : ∀ i j, frobInner (E i) (E j) = if i = j then 1 else 0) :
    (rowNoiseLaw d).real {z | ∃ u : Fin d → ℝ, Roadmap.enorm u = 1 ∧
      12 * Real.sqrt d < |Roadmap.qf (frobBasisProjection E (tracelessGaussian z.2.2)) u|} ≤
        2 * Real.exp (-4 * (d : ℝ)) := by
  have h := frobBasisProjection_tracelessGaussian_tail hd E hs htr ho
    (t := 4 * Real.sqrt d) (by positivity)
  rw [show 3 * (4 * Real.sqrt d) = 12 * Real.sqrt d by ring] at h
  refine h.trans ?_
  have h9 : (9 : ℝ) ≤ Real.exp 4 := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 3) h3]
  calc
    _ ≤ (Real.exp 4)^d * (2 * Real.exp (-(4 * Real.sqrt d)^2/2)) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
      congr 2
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

end EllipsoidFitting.CriticalCLT
