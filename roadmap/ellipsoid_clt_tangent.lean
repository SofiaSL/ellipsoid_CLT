import roadmap.ellipsoid_clt_models
import roadmap.gaussian_rotation
import proof.polynomial.angular

/-!
# The tangent projection of a uniform Gaussian direction

Computes the mean bilinear entries of the tangent projection on traceless symmetric
probes and splits each centered entry into a quadratic and a quartic term with zero
spherical mean. The spherical moments are transported from the scaled Gaussian law
to the standard Gaussian law used in the signed interpolation. Orthonormal traceless probes
of the independent Gaussian matrix have a joint standard normal law. This gives exponential
lower tails for the projection energy of both the angular matrix and the one-leg row.
-/

open MeasureTheory Matrix ProbabilityTheory
open EllipsoidFitting.Graph.RemainingScaffold
namespace EllipsoidFitting.CriticalCLT

noncomputable section

private lemma unitDir_mem_cube {d : ℕ} (g : Fin d → ℝ) :
    unitDir g ∈ Set.Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) := by
  by_cases hg : g = 0
  · subst g
    simp only [unitDir, smul_zero]
    exact ⟨fun i => by norm_num, fun i => by norm_num⟩
  have hn := unitDir_dot_self_of_ne_zero hg
  have h (i : Fin d) : unitDir g i * unitDir g i ≤ 1 := by
    rw [← hn]
    exact Finset.single_le_sum (f := fun j => unitDir g j * unitDir g j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact ⟨fun i => by nlinarith [h i], fun i => by nlinarith [h i]⟩

lemma integrable_unitDir_test {d : ℕ} (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) :
    Integrable (fun g => f (unitDir g)) (standardPointLaw d) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (α := Fin d → ℝ) (a := fun _ => (-1 : ℝ))
    (b := fun _ => (1 : ℝ))).bddAbove_image hf.norm.continuousOn
  exact Integrable.of_bound (hf.measurable.comp measurable_unitDir).aestronglyMeasurable C
    (ae_of_all _ fun g => hC ⟨_, unitDir_mem_cube g, rfl⟩)

private lemma unitDir_standard_integral {d : ℕ} (hd : 0 < d) (f : (Fin d → ℝ) → ℝ)
    (hf : Measurable f) :
    (∫ g, f (unitDir g) ∂standardPointLaw d) = ∫ g, f (unitDir g) ∂gaussianPoint d := by
  rw [gaussianPoint_eq_map_smul, integral_map (f := fun x => f (unitDir x))
    (by fun_prop) (hf.comp measurable_unitDir).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with g
  apply congrArg f
  have hc : 0 < (Real.sqrt d)⁻¹ := by positivity
  let c : ℝ := (Real.sqrt d)⁻¹
  change unitDir g = unitDir (c • g)
  unfold unitDir
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
    _root_.mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Bilinear entry of the tangent projection for a unit direction. -/
def angularTangentEntry {d : ℕ} (A B : Mat d) (u : Fin d → ℝ) :=
  2 * ((A *ᵥ u) ⬝ᵥ (B *ᵥ u) - (u ⬝ᵥ (A *ᵥ u)) * (u ⬝ᵥ (B *ᵥ u)))

private theorem mean_double_dot {d : ℕ} (hd : 0 < d) (A B : Mat d) :
    (∫ g, 2 * ((A *ᵥ unitDir g) ⬝ᵥ (B *ᵥ unitDir g)) ∂standardPointLaw d) =
      2 * frobInner A B / d := by
  rw [unitDir_standard_integral hd (fun u => 2 * ((A *ᵥ u) ⬝ᵥ (B *ᵥ u))) (by fun_prop)]
  let C := Aᵀ * B + Bᵀ * A
  have hC : C.IsSymm := by simp [C, IsSymm, transpose_add, transpose_mul, add_comm]
  have htr : C.trace = 2 * frobInner A B := by
    dsimp only [C]
    rw [trace_add, ← frobInner, ← frobInner, frobInner_comm B A]
    ring
  let q (T : Mat d) (u : Fin d → ℝ) := u ⬝ᵥ (T *ᵥ u)
  have hCe (u : Fin d → ℝ) : q C u = 2 * ((A *ᵥ u) ⬝ᵥ (B *ᵥ u)) := by
    dsimp only [q, C]
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec u Aᵀ, Matrix.dotProduct_mulVec u Bᵀ,
      vecMul_transpose, vecMul_transpose]
    rw [dotProduct_comm (B *ᵥ u)]
    ring
  have hn : ∀ᵐ g ∂gaussianPoint d, q 1 (unitDir g) = 1 := by
    let : NullSingletonClass (gaussianReal 0 ((d : NNReal)⁻¹)) :=
      nullSingletonClass_gaussianReal (inv_ne_zero (by exact_mod_cast hd.ne'))
    let : NullSingletonClass (gaussianPoint d) := by
      unfold gaussianPoint
      exact Measure.pi_nullSingletonClass ⟨0, hd⟩
    have hzero : ∀ᵐ g ∂gaussianPoint d, g ≠ 0 := by
      rw [ae_iff]
      simpa only [ne_eq, not_not, Set.ofPred_eq_eq_singleton] using
        (measure_singleton (μ := gaussianPoint d) 0)
    filter_upwards [hzero] with g hg
    simpa only [q, one_mulVec] using unitDir_dot_self_of_ne_zero hg
  have hmean : (∫ g, q C (unitDir g) ∂gaussianPoint d) =
      (2 * frobInner C 1 + C.trace * (1 : Mat d).trace) / ((d : ℝ) * (d + 2)) := by
    convert integral_unitDir_quadratic_mul hd C 1 hC isSymm_one using 1
    apply integral_congr_ae
    filter_upwards [hn] with g hg
    change q C _ = q C _ * q 1 _
    rw [hg, mul_one]
  simp_rw [← hCe]
  rw [hmean, frobInner_one_right, htr, trace_one, Fintype.card_fin]
  field_simp
  ring

/-- The angular second moment of two traceless symmetric probes under the standard point law. -/
theorem mean_unitDir_quadratic_mul {d : ℕ} (hd : 0 < d) (A B : Mat d)
    (hA : A.IsSymm) (hB : B.IsSymm) (htA : A.trace = 0) (htB : B.trace = 0) :
    (∫ g, (unitDir g ⬝ᵥ (A *ᵥ unitDir g)) * (unitDir g ⬝ᵥ (B *ᵥ unitDir g))
      ∂standardPointLaw d) = 2 * frobInner A B / ((d : ℝ) * (d + 2)) := by
  rw [unitDir_standard_integral hd (fun u => (u ⬝ᵥ (A *ᵥ u)) * (u ⬝ᵥ (B *ᵥ u))) (by fun_prop)]
  simpa only [htA, htB, mul_zero, add_zero] using integral_unitDir_quadratic_mul hd A B hA hB

/-- The tangent projection averages to `2/(d + 2)` times the identity on the traceless
symmetric matrices. This is the bilinear entry against any pair of fixed probes. -/
theorem mean_angularTangentEntry {d : ℕ} (hd : 0 < d) (A B : Mat d)
    (hA : A.IsSymm) (hB : B.IsSymm) (htA : A.trace = 0) (htB : B.trace = 0) :
    (∫ g, angularTangentEntry A B (unitDir g) ∂standardPointLaw d) =
      2 / ((d : ℝ) + 2) * frobInner A B := by
  unfold angularTangentEntry
  simp_rw [mul_sub]
  rw [integral_sub
    (integrable_unitDir_test (fun u => 2 * ((A *ᵥ u) ⬝ᵥ (B *ᵥ u))) (by fun_prop))
    ((integrable_unitDir_test (fun u => (u ⬝ᵥ (A *ᵥ u)) * (u ⬝ᵥ (B *ᵥ u)))
      (by fun_prop)).const_mul 2), mean_double_dot hd, integral_const_mul,
    mean_unitDir_quadratic_mul hd A B hA hB htA htB]
  field_simp
  ring

/-- Quadratic component of a centered tangent-projection entry, evaluated on the unit sphere. -/
def angularTangentQuadratic {d : ℕ} (A B : Mat d) (u : Fin d → ℝ) : ℝ :=
  (d : ℝ) / (d + 4) * (2 * ((A *ᵥ u) ⬝ᵥ (B *ᵥ u)) - 2 * frobInner A B / d)

/-- Quartic component of a centered tangent-projection entry, evaluated on the unit sphere. -/
def angularTangentQuartic {d : ℕ} (A B : Mat d) (u : Fin d → ℝ) : ℝ :=
  -2 * ((u ⬝ᵥ (A *ᵥ u)) * (u ⬝ᵥ (B *ᵥ u)) - 2 / ((d : ℝ) + 4) *
    (2 * ((A *ᵥ u) ⬝ᵥ (B *ᵥ u)) - 2 * frobInner A B / d) -
    2 * frobInner A B / ((d : ℝ) * (d + 2)))

/-- The centered angular factor splits exactly before any estimate on the test Hessian. -/
theorem angularTangentEntry_centered {d : ℕ} (hd : 0 < d) (A B : Mat d) (u : Fin d → ℝ) :
    angularTangentEntry A B u - 2 / ((d : ℝ) + 2) * frobInner A B =
      angularTangentQuadratic A B u + angularTangentQuartic A B u := by
  unfold angularTangentEntry angularTangentQuadratic angularTangentQuartic
  field_simp
  ring

/-- Each component averages to zero without multiplying by a direction-dependent test. -/
theorem mean_angularTangent_components {d : ℕ} (hd : 0 < d) (A B : Mat d)
    (hA : A.IsSymm) (hB : B.IsSymm) (htA : A.trace = 0) (htB : B.trace = 0) :
    (∫ g, angularTangentQuadratic A B (unitDir g) ∂standardPointLaw d) = 0 ∧
      (∫ g, angularTangentQuartic A B (unitDir g) ∂standardPointLaw d) = 0 := by
  have h₂ : (∫ g, angularTangentQuadratic A B (unitDir g) ∂standardPointLaw d) = 0 := by
    unfold angularTangentQuadratic
    rw [integral_const_mul, integral_sub
      (integrable_unitDir_test (fun u => 2 * ((A *ᵥ u) ⬝ᵥ (B *ᵥ u))) (by fun_prop))
      (integrable_const _), mean_double_dot hd]
    simp
  refine ⟨h₂, ?_⟩
  have h (g : Fin d → ℝ) := angularTangentEntry_centered hd A B (unitDir g)
  have he := integral_congr_ae (ae_of_all (standardPointLaw d) h)
  rw [integral_sub (integrable_unitDir_test (angularTangentEntry A B)
      (by unfold angularTangentEntry; fun_prop)) (integrable_const _),
    integral_add (integrable_unitDir_test (angularTangentQuadratic A B)
      (by unfold angularTangentQuadratic; fun_prop)) (integrable_unitDir_test (angularTangentQuartic A B)
      (by unfold angularTangentQuartic; fun_prop)), h₂, mean_angularTangentEntry hd A B hA hB htA htB]
    at he
  simpa using he.symm

/-! ## Gaussian projection onto fixed traceless directions -/

open WithLp

/-- Responses to an orthonormal family of traceless symmetric probes are independent
standard normals, including when the family spans a proper subspace. -/
theorem measurePreserving_tracelessGaussian_probes {d h : ℕ} (A : Fin h → Mat d)
    (hs : ∀ i, (A i).IsSymm) (ht : ∀ i, (A i).trace = 0)
    (ho : ∀ i j, frobInner (A i) (A j) = if i = j then 1 else 0) :
    MeasurePreserving (fun (z : RowNoise d) i => frobInner (tracelessGaussian z.2.2) (A i))
      (rowNoiseLaw d) (standardPointLaw h) := by
  let Y (z : RowNoise d) (i : Fin h) := frobInner (tracelessGaussian z.2.2) (A i)
  have hY : Measurable Y := by
    unfold Y
    simp only [frobInner_eq_sum]
    apply Measurable.of_eval
    intro i
    simp only [tracelessGaussian, canonicalGaussian, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, Matrix.of_apply, Matrix.trace,
      Matrix.diag, Matrix.one_apply]
    fun_prop
  refine ⟨hY, ?_⟩
  let e := MeasurableEquiv.toLp 2 (Fin h → ℝ)
  apply e.map_measurableEquiv_injective
  apply Measure.ext_of_charFun
  funext t
  change charFun (((rowNoiseLaw d).map Y).map (toLp 2)) t =
    charFun ((standardPointLaw h).map (toLp 2)) t
  rw [Measure.map_map (by fun_prop) hY]
  rw [charFun_map_eq_charFun_map_inner_one (μ := rowNoiseLaw d) (by fun_prop) t,
    charFun_map_eq_charFun_map_inner_one (μ := standardPointLaw h) (by fun_prop) t]
  let B : Mat d := ∑ i, t i • A i
  have hBs : B.IsSymm := by simp [B, IsSymm, Matrix.transpose_sum, (hs _).eq]
  have hBt : B.trace = 0 := by simp [B, Matrix.trace_sum, Matrix.trace_smul, ht]
  have hB (P : Mat d) : frobInner P B = ∑ i, t i * frobInner P (A i) := by
    have he : frobInner P B = ∑ i, frobInner P (t i • A i) := by
      simp [B, frobInner, Matrix.mul_sum, Matrix.trace_sum]
    rw [he]
    congr 1
    funext i
    rw [frobInner_comm P, frobInner_smul_left, frobInner_comm]
  have hBB : frobInner B B = ∑ i, t i ^ 2 := by
    rw [hB]
    apply Finset.sum_congr rfl
    intro i _
    rw [frobInner_comm B, hB]
    simp [ho, sq]
  have hp (z : RowNoise d) :
      inner ℝ ((toLp 2 ∘ Y) z) t = frobInner (tracelessGaussian z.2.2) B := by
    simp [PiLp.inner_apply, hB, Y, mul_comm]
  have hq (x : Fin h → ℝ) : inner ℝ (toLp 2 x) t = ∑ i, t i * x i := by
    simp [PiLp.inner_apply]
  rw [show (fun z : RowNoise d => inner ℝ ((toLp 2 ∘ Y) z) t) = _ from funext hp]
  rw [show (fun x : Fin h → ℝ => inner ℝ (toLp 2 x) t) = _ from funext hq]
  rw [tracelessGaussian_probe_law B hBs hBt]
  change _ = charFun ((Graph.GaussianQuadratic.standardGaussian h).map _) _
  rw [Roadmap.gammaN_map_dot]
  congr 2
  apply Subtype.ext
  simp [← hBB, max_eq_left (frobInner_self_nonneg B)]

/-- The squared Frobenius norm of the projection onto the span of these probes has
the law of the squared length of an `h`-dimensional standard Gaussian vector. -/
theorem tracelessGaussian_projection_energy_law {d h : ℕ} (A : Fin h → Mat d)
    (hs : ∀ i, (A i).IsSymm) (ht : ∀ i, (A i).trace = 0)
    (ho : ∀ i j, frobInner (A i) (A j) = if i = j then 1 else 0) :
    (rowNoiseLaw d).map (fun z => ∑ i, (frobInner (tracelessGaussian z.2.2) (A i)) ^ 2) =
      (standardPointLaw h).map radiusSq := by
  have hY := measurePreserving_tracelessGaussian_probes A hs ht ho
  rw [← hY.map_eq, Measure.map_map (by unfold radiusSq; fun_prop) hY.measurable]
  rfl

/-- Lower-tail estimate for the squared norm of a standard Gaussian point. -/
theorem radiusSq_lower_tail {h : ℕ} (hh : 0 < h) (t : ℝ) (ht0 : 0 ≤ t) :
    (standardPointLaw h).real {x | radiusSq x ≤ h - t} ≤ Real.exp (-(t ^ 2 / (8 * h))) := by
  apply le_trans (measureReal_mono (μ := standardPointLaw h)
    (s₂ := {x | t ≤ -∑ i, (x i ^ 2 - 1)}) ?_) (Roadmap.chi_sum_lower_tail h hh t ht0)
  intro x hx
  change (∑ i, x i ^ 2) ≤ h - t at hx
  simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith

/-- The chance that a fixed background subspace receives projection energy at least
`t` below its dimension is exponentially small in `t²/h`. -/
theorem tracelessGaussian_projection_lower_tail {d h : ℕ} (hh : 0 < h) (A : Fin h → Mat d)
    (hs : ∀ i, (A i).IsSymm) (ht : ∀ i, (A i).trace = 0)
    (ho : ∀ i j, frobInner (A i) (A j) = if i = j then 1 else 0)
    (t : ℝ) (ht0 : 0 ≤ t) :
    (rowNoiseLaw d).real {z | (∑ i, (frobInner (tracelessGaussian z.2.2) (A i)) ^ 2) ≤ h - t} ≤
      Real.exp (-(t ^ 2 / (8 * h))) := by
  have hp := measurePreserving_tracelessGaussian_probes A hs ht ho
  let D : Set (Fin h → ℝ) := {x | radiusSq x ≤ h - t}
  have hD : MeasurableSet D := measurableSet_le (by unfold radiusSq; fun_prop) measurable_const
  have he := map_measureReal_apply (μ := rowNoiseLaw d) hp.measurable hD
  rw [hp.map_eq] at he
  change (rowNoiseLaw d).real ((fun z i => frobInner (tracelessGaussian z.2.2) (A i)) ⁻¹' D) ≤ _
  rw [← he]
  exact radiusSq_lower_tail hh t ht0

/-- Including both independent radii of a one-leg row preserves a lower bound
proportional to the subspace dimension, outside exponentially small noise tails. -/
theorem oneLeg_projection_lower_tail {d h : ℕ} (hd : 0 < d) (hh : 0 < h)
    (A : Fin h → Mat d) (hs : ∀ i, (A i).IsSymm) (ht : ∀ i, (A i).trace = 0)
    (ho : ∀ i j, frobInner (A i) (A j) = if i = j then 1 else 0) :
    (rowNoiseLaw d).real {z | (∑ i, (frobInner (oneLegRow z) (A i)) ^ 2) ≤ (h : ℝ) / 8} ≤
      2 * Real.exp (-(d : ℝ) / 32) + Real.exp (-(h : ℝ) / 32) := by
  let D : Set (Fin d → ℝ) := {x | radiusSq x ≤ (d : ℝ) / 2}
  have hD : MeasurableSet D := measurableSet_le (by unfold radiusSq; fun_prop) measurable_const
  have hdim (n : ℕ) (hn : 0 < n) : -(((n : ℝ)/2) ^ 2 / (8 * n)) = -(n : ℝ) / 32 := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  have hr : (standardPointLaw d).real D ≤ Real.exp (-(d : ℝ) / 32) := by
    have hb := radiusSq_lower_tail hd ((d : ℝ) / 2) (by positivity)
    rwa [hdim d hd, show (d : ℝ) - d / 2 = d / 2 by ring] at hb
  have hp : MeasurePreserving Prod.fst (rowNoiseLaw d) (standardPointLaw d) :=
    measurePreserving_fst
  have hg : MeasurePreserving (fun z : RowNoise d => z.2.1) (rowNoiseLaw d)
      (standardPointLaw d) := measurePreserving_fst.comp measurePreserving_snd
  let E : Set (RowNoise d) := {z | (∑ i, (frobInner (tracelessGaussian z.2.2) (A i)) ^ 2) ≤ (h : ℝ)/2}
  have hE : (rowNoiseLaw d).real E ≤ Real.exp (-(h : ℝ)/32) := by
    have hb := tracelessGaussian_projection_lower_tail hh A hs ht ho ((h : ℝ)/2) (by positivity)
    rwa [hdim h hh, show (h : ℝ) - h/2 = h/2 by ring] at hb
  have he (z : RowNoise d) (i : Fin h) :
      frobInner (oneLegRow z) (A i) =
        oneLegScale d (radiusSq z.1) (radiusSq z.2.1) * frobInner (tracelessGaussian z.2.2) (A i) := by
    simp [oneLegRow, frobInner_add_left, frobInner_smul_left, traceAxis, frobInner_one_left, ht]
  have hsub : {z | (∑ i, (frobInner (oneLegRow z) (A i)) ^ 2) ≤ (h : ℝ)/8} ⊆
      ((Prod.fst ⁻¹' D) ∪ ((fun z : RowNoise d => z.2.1) ⁻¹' D)) ∪ E := by
    intro z hz
    by_contra hbad
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, D, E, not_le] at hbad
    have hdd : (0 : ℝ) < d := by exact_mod_cast hd
    have hpos : 0 ≤ radiusSq z.1 * radiusSq z.2.1 := mul_nonneg (by linarith [hbad.1.1]) (by linarith [hbad.1.2])
    have hsq : 1/4 ≤ (oneLegScale d (radiusSq z.1) (radiusSq z.2.1)) ^ 2 := by
      rw [oneLegScale, div_pow, Real.sq_sqrt hpos, le_div_iff₀ (by positivity)]
      have hh' := mul_le_mul hbad.1.1.le hbad.1.2.le (by positivity) (by linarith [hbad.1.1])
      nlinarith
    change (∑ i, (frobInner (oneLegRow z) (A i)) ^ 2) ≤ (h : ℝ)/8 at hz
    simp only [he, mul_pow, ← Finset.mul_sum] at hz
    nlinarith [mul_le_mul_of_nonneg_right hsq
      (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (frobInner (tracelessGaussian z.2.2) (A i))))]
  have hpp := map_measureReal_apply (μ := rowNoiseLaw d) hp.measurable hD
  have hgg := map_measureReal_apply (μ := rowNoiseLaw d) hg.measurable hD
  rw [hp.map_eq] at hpp
  rw [hg.map_eq] at hgg
  apply (measureReal_mono hsub).trans
  apply (measureReal_union_le _ _).trans
  have hu := measureReal_union_le (μ := rowNoiseLaw d) (Prod.fst ⁻¹' D) ((fun z : RowNoise d => z.2.1) ⁻¹' D)
  linarith


end
end EllipsoidFitting.CriticalCLT
