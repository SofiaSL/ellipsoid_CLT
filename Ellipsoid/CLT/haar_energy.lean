import Ellipsoid.Library.random_matrix.gaussian
import Ellipsoid.CLT.models
import Ellipsoid.CLT.profile

/-! # Projection energy under trace stretch -/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators Topology

namespace EllipsoidFitting.CriticalCLT

noncomputable section

/-- Linear stretch along the unit trace axis, with multiplier 1+a. -/
def stretchTrace {d : ℕ} (a : ℝ) (X : Mat d) : Mat d :=
  X + (a * frobInner (traceAxis d) X) • traceAxis d

/-- Squared norm of the projection onto the stretched PSD cone written as a
variational supremum. At positive trace multiplier the cone is closed. -/
def projectionEnergy {d : ℕ} (a : ℝ) (H : Mat d) : ℝ :=
  sSup {q : ℝ | ∃ X : Mat d, X.PosSemidef ∧
    q = 2 * frobInner H (stretchTrace a X) - frobInner (stretchTrace a X) (stretchTrace a X)}

/-- Sum of the positive eigenvalues as support of the operator interval [0,I]. -/
def positiveTrace {d : ℕ} (H : Mat d) : ℝ :=
  sSup {q : ℝ | ∃ X : Mat d, X.PosSemidef ∧ ((1 : Mat d)-X).PosSemidef ∧ q = frobInner H X}

def haarMatrix {d : ℕ} (z : RowNoise d) : Mat d := canonicalGaussian z.2.2

def energyRV (d : ℕ) (t : ℝ) (z : RowNoise d) : ℝ :=
  projectionEnergy (t / d) (haarMatrix z)

def statDimension (d : ℕ) (t : ℝ) : ℝ := ∫ z, energyRV d t z ∂rowNoiseLaw d

private theorem haar_raw_coord {d : ℕ} (i j : Fin d) :
    MeasurePreserving (fun z : RowNoise d => z.2.2 i j) (rowNoiseLaw d) (gaussianReal 0 1) := by
  have hrow := measurePreserving_eval (fun _ : Fin d => standardPointLaw d) i
  have hcol : MeasurePreserving (fun g : Fin d → ℝ => g j) (standardPointLaw d)
      (gaussianReal 0 1) := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j
  have hmat : MeasurePreserving (fun z : RowNoise d => z.2.2) (rowNoiseLaw d)
      (Measure.pi fun _ : Fin d => standardPointLaw d) :=
    (measurePreserving_snd (μ := standardPointLaw d)).comp
      (measurePreserving_snd (μ := standardPointLaw d))
  exact hcol.comp (hrow.comp hmat)

private theorem haar_raw_integrable_fourth {d : ℕ} (i j : Fin d) :
    Integrable (fun z : RowNoise d => (z.2.2 i j)^4) (rowNoiseLaw d) :=
  ((haar_raw_coord i j).integrable_comp (Graph.gaussian_pow_integrable 1 4).aestronglyMeasurable).2
    (Graph.gaussian_pow_integrable 1 4)

private theorem haar_raw_fourth {d : ℕ} (i j : Fin d) :
    (∫ z : RowNoise d, (z.2.2 i j)^4 ∂rowNoiseLaw d) = 3 := by
  have h := haar_raw_coord i j
  have he : (∫ x : ℝ, x^4 ∂gaussianReal 0 1) = 3 := by
    simpa using Graph.gaussian_moment_four 1
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (by fun_prop)] at he
  exact he

/-- Symmetrization contracts the Frobenius norm. Cauchy-Schwarz then reduces its
fourth power to a sum of fourth powers of the raw Gaussian entries. -/
private theorem haar_norm_fourth_le {d : ℕ} (z : RowNoise d) :
    (frobInner (haarMatrix z) (haarMatrix z))^2 ≤
      (d : ℝ)^2 * ∑ i, ∑ j, (z.2.2 i j)^4 := by
  have hc : frobInner (haarMatrix z) (haarMatrix z) ≤ ∑ i, ∑ j, (z.2.2 i j)^2 := by
    rw [frobInner_eq_sum]
    calc
      _ ≤ ∑ i, ∑ j, ((z.2.2 i j)^2 + (z.2.2 j i)^2) / 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simp only [haarMatrix, canonicalGaussian, Matrix.smul_apply, Matrix.add_apply,
          Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
        nlinarith [sq_nonneg (z.2.2 i j - z.2.2 j i)]
      _ = _ := by
        simp only [← Finset.sum_div, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun j i => (z.2.2 i j)^2)]
        ring
  refine (pow_le_pow_left₀ (frobInner_self_nonneg _) hc 2).trans ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d × Fin d => (1 : ℝ))
    (fun p => (z.2.2 p.1 p.2)^2)
  simpa [Fintype.sum_prod_type, ← pow_mul, sq (d : ℝ)] using h

/-- The squared Frobenius norm of the symmetric probe belongs to L². -/
theorem haar_norm_memLp (d : ℕ) :
    MemLp (fun z : RowNoise d => frobInner (haarMatrix z) (haarMatrix z)) 2 (rowNoiseLaw d) := by
  have hm : Measurable (fun z : RowNoise d => frobInner (haarMatrix z) (haarMatrix z)) := by
    simp only [frobInner_eq_sum, haarMatrix, canonicalGaussian, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
    fun_prop
  have hi := integrable_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum Finset.univ fun j _ => haar_raw_integrable_fourth (d := d) i j
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  exact (hi.const_mul ((d : ℝ)^2)).mono_nonneg (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _) (.of_forall haar_norm_fourth_le)

/-- The fourth moment bound uses only the scalar Gaussian fourth moment. -/
theorem haar_norm_fourth (d : ℕ) :
    (∫ z : RowNoise d, (frobInner (haarMatrix z) (haarMatrix z))^2 ∂rowNoiseLaw d) ≤
      3 * (d : ℝ)^4 := by
  have hi (i : Fin d) := integrable_finsetSum Finset.univ fun j _ => haar_raw_integrable_fourth i j
  have hs := integrable_finsetSum Finset.univ fun i _ => hi i
  refine (integral_mono (haar_norm_memLp d).integrable_sq (hs.const_mul ((d : ℝ)^2))
    haar_norm_fourth_le).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_finsetSum _ (fun j _ => haar_raw_integrable_fourth _ j), haar_raw_fourth]
  simp
  ring

private theorem energy_values_bounds {d : ℕ} (a : ℝ) (H : Mat d) :
    let S := {q : ℝ | ∃ X : Mat d, X.PosSemidef ∧
      q = 2 * frobInner H (stretchTrace a X) - frobInner (stretchTrace a X) (stretchTrace a X)}
    0 ∈ S ∧ frobInner H H ∈ upperBounds S := by
  refine ⟨⟨0, PosSemidef.zero, ?_⟩, ?_⟩
  · simp [stretchTrace, frobInner]
  rintro q ⟨X, _, rfl⟩
  have h := frobInner_self_nonneg (H - stretchTrace a X)
  rw [frobInner_sub_right, frobInner_comm _ H, frobInner_comm _ (stretchTrace a X),
    frobInner_sub_right, frobInner_sub_right, frobInner_comm (stretchTrace a X) H] at h
  linarith

/-- Stretching the cone leaves zero feasible, and completing the square
bounds every candidate by the squared Frobenius norm. -/
theorem projectionEnergy_bounds {d : ℕ} (a : ℝ) (H : Mat d) :
    0 ≤ projectionEnergy a H ∧ projectionEnergy a H ≤ frobInner H H := by
  have h := energy_values_bounds a H
  exact ⟨le_csSup ⟨_, h.2⟩ h.1, csSup_le ⟨_, h.1⟩ h.2⟩

private theorem measurable_projectionEnergy (d : ℕ) (a : ℝ) :
    Measurable (fun H : Mat d => projectionEnergy a H) := by
  apply measurable_of_Ioi
  intro b
  have he : {H : Mat d | b < projectionEnergy a H} =
      ⋃ X : Mat d, ⋃ _ : X.PosSemidef, {H |
        b < 2 * frobInner H (stretchTrace a X) - frobInner (stretchTrace a X) (stretchTrace a X)} := by
    ext H
    have h := energy_values_bounds a H
    rw [Set.mem_ofPred, projectionEnergy, lt_csSup_iff ⟨_, h.2⟩ ⟨_, h.1⟩]
    simp
  change MeasurableSet {H : Mat d | b < projectionEnergy a H}
  rw [he]
  exact (isOpen_iUnion fun X => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (by unfold frobInner; fun_prop)).measurableSet

private theorem measurable_haarMatrix (d : ℕ) : Measurable (haarMatrix (d := d)) := by
  apply Continuous.measurable
  unfold haarMatrix canonicalGaussian
  fun_prop

/-- The deformed energy is square integrable even for a singular stretch. -/
theorem energyRV_memLp (d : ℕ) (t : ℝ) :
    MemLp (energyRV d t) 2 (rowNoiseLaw d) := by
  refine (haar_norm_memLp d).mono'
    (((measurable_projectionEnergy d (t / d)).comp (measurable_haarMatrix d)).aestronglyMeasurable)
    (.of_forall fun z => ?_)
  have h := projectionEnergy_bounds (t / d) (haarMatrix z)
  rw [energyRV, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- A spectral projector supporting the first summand and annihilating the second
attains the supremum over the positive operator interval. -/
private theorem haar_positiveTrace_sub {d : ℕ} {P Q S : Mat d}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hS : S.PosSemidef) (hT : (1 - S).PosSemidef)
    (hp : P * S = P) (hq : Q * S = 0) : positiveTrace (P - Q) = P.trace := by
  have hPt : Pᵀ = P := hP.isHermitian.isSymm
  have hQt : Qᵀ = Q := hQ.isHermitian.isSymm
  unfold positiveTrace
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨S, hS, hT, ?_⟩
    rw [frobInner, Matrix.transpose_sub, hPt, hQt, sub_mul, hp, hq, sub_zero]
  · rintro _ ⟨X, hX, hI, rfl⟩
    have hb := frobInner_nonneg_of_posSemidef hP hI
    rw [frobInner_sub_right, frobInner_one_right] at hb
    rw [frobInner_comm, frobInner_sub_right, frobInner_comm X P, frobInner_comm X Q]
    linarith [frobInner_nonneg_of_posSemidef hQ hX]

/-- Positive and negative spectral parts of a real symmetric matrix are orthogonal.
Their traces are the support values on the interval between zero and the identity. -/
theorem haar_positive_part {d : ℕ} (H : Mat d) (hH : H.IsSymm) :
    ∃ P Q : Mat d, P.PosSemidef ∧ Q.PosSemidef ∧ H = P - Q ∧ frobInner P Q = 0 ∧
      positiveTrace H = P.trace ∧ positiveTrace (-H) = Q.trace := by
  have h := Matrix.isHermitian_iff_isSymm.mpr hH
  let U := Unitary.conjStarAlgAut ℝ (Mat d) h.eigenvectorUnitary
  let D (b : Fin d → ℝ) := U (diagonal b)
  have hD (b : Fin d → ℝ) (hb : ∀ i, 0 ≤ b i) : (D b).PosSemidef := by
    have ht := (posSemidef_diagonal_iff.mpr hb).mul_mul_conjTranspose_same
      (h.eigenvectorUnitary : Mat d)
    simpa only [D, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using ht
  let l := h.eigenvalues
  let p (i : Fin d) := max (l i) 0
  let q (i : Fin d) := max (-l i) 0
  let s (i : Fin d) : ℝ := if 0 < l i then 1 else 0
  have hP := hD p (fun i => le_max_right _ _)
  have hQ := hD q (fun i => le_max_right _ _)
  have hS := hD s (fun i => by unfold s; split <;> norm_num)
  have hT : (1 - D s).PosSemidef := by
    have he : 1 - D s = D (fun i => 1 - s i) := by
      simp only [D, ← diagonal_sub, diagonal_one, map_sub, map_one]
    rw [he]
    exact hD _ (fun i => by unfold s; split <;> norm_num)
  have hp : D p * D s = D p := by
    have he : (fun i => p i * s i) = p := by
      funext i
      by_cases hi : 0 < l i
      · simp [s, hi]
      · simp [s, hi, p, max_eq_right (le_of_not_gt hi)]
    simp only [D, ← map_mul, diagonal_mul_diagonal, he]
  have hq : D q * D s = 0 := by
    have he : (fun i => q i * s i) = fun _ => (0 : ℝ) := by
      funext i
      by_cases hi : 0 < l i
      · simp [s, hi, q, max_eq_right (neg_nonpos.mpr hi.le)]
      · simp [s, hi]
    simp only [D, ← map_mul, diagonal_mul_diagonal, he, diagonal_zero, map_zero]
  have hdiff : H = D p - D q := by
    have he : (fun i => p i - q i) = l := by
      funext i
      unfold p q
      rcases le_total 0 (l i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
      · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
    simp only [D, ← map_sub, diagonal_sub, he]
    simpa [U, l] using h.spectral_theorem
  refine ⟨D p, D q, hP, hQ, hdiff, ?_, ?_, ?_⟩
  · have ht : (D p)ᵀ = D p := hP.isHermitian.isSymm
    have hs : (D s)ᵀ = D s := hS.isHermitian.isSymm
    have hu : (D q)ᵀ = D q := hQ.isHermitian.isSymm
    have hz := congrArg Matrix.transpose hq
    rw [Matrix.transpose_mul, hs, hu, Matrix.transpose_zero] at hz
    rw [frobInner, ht, ← hp, Matrix.mul_assoc, hz, mul_zero, Matrix.trace_zero]
  · rw [hdiff]
    exact haar_positiveTrace_sub hP hQ hS hT hp hq
  · rw [hdiff, neg_sub]
    exact haar_positiveTrace_sub hQ hP hT (by simpa using hS)
      (by rw [mul_sub, mul_one, hq, sub_zero]) (by rw [mul_sub, mul_one, hp, sub_self])

private theorem haar_frob_smul (d : ℕ) (X Y : Mat d) (c : ℝ) :
    frobInner X (c • Y) = c * frobInner X Y := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

private theorem haar_traceAxis_unit {d : ℕ} (hd : 0 < d) :
    frobInner (traceAxis d) (traceAxis d) = 1 := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  rw [traceAxis, frobInner_smul_left, haar_frob_smul, frobInner_one_left,
    Matrix.trace_one, Fintype.card_fin, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hp.le,
    inv_mul_cancel₀ hp.ne']

private theorem haar_norm_expectation (d : ℕ) :
    (∫ z : RowNoise d, frobInner (haarMatrix z) (haarMatrix z) ∂rowNoiseLaw d) =
      2 * haarCenter d := by
  let μ := Measure.pi fun _ : Fin d => standardPointLaw d
  have hmat : MeasurePreserving (fun z : RowNoise d => z.2.2) (rowNoiseLaw d) μ :=
    (measurePreserving_snd (μ := standardPointLaw d)).comp
      (measurePreserving_snd (μ := standardPointLaw d))
  have he (i j : Fin d) : MeasurePreserving (fun a => a i j) μ (gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j).comp
      (measurePreserving_eval (fun _ : Fin d => standardPointLaw d) i)
  have hlp (i j : Fin d) : MemLp (fun a => a i j) 2 μ :=
    IsGaussian.memLp_two_id.comp_measurePreserving (he i j)
  have hsq (i j : Fin d) : (∫ a, (a i j)^2 ∂μ) = 1 := by
    have h := Graph.gaussian_moment_two 1
    rw [← (he i j).map_eq, integral_map (he i j).measurable.aemeasurable (by fun_prop)] at h
    simpa using h
  have hcross (i j : Fin d) : (∫ a, a i j * a j i ∂μ) = if j = i then 1 else 0 := by
    by_cases hji : j = i
    · subst j
      simp [← sq, hsq]
    rw [ite_eq_right hji]
    have hind := iIndepFun_pi (μ := fun _ : Fin d => standardPointLaw d)
      (X := fun _ => id) (fun _ => aemeasurable_id)
    have h := (hind.indepFun (Ne.symm hji)).comp (measurable_pi_apply j) (measurable_pi_apply i)
    have hz : (∫ a, a i j ∂μ) = 0 := by
      have h0 := integral_id_gaussianReal (μ := 0) (v := 1)
      rw [← (he i j).map_eq, integral_map (he i j).measurable.aemeasurable (by fun_prop)] at h0
      exact h0
    refine (h.integral_mul_eq_mul_integral (hlp i j).aestronglyMeasurable
      (hlp j i).aestronglyMeasurable).trans ?_
    exact (congrArg (fun x => x * ∫ a, a j i ∂μ) hz).trans (zero_mul _)
  have hm (i j : Fin d) : MemLp (fun a => canonicalGaussian a i j) 2 μ :=
    ((hlp i j).add (hlp j i)).const_mul (2 : ℝ)⁻¹
  have hentry (i j : Fin d) :
      (∫ a, canonicalGaussian a i j * canonicalGaussian a i j ∂μ) =
        1/2 + (if j = i then 1/2 else 0) := by
    have hr (a : Fin d → Fin d → ℝ) :
        canonicalGaussian a i j * canonicalGaussian a i j =
          (1/4) * ((a i j)^2 + (a j i)^2) + (1/2) * (a i j * a j i) := by
      simp only [canonicalGaussian, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
      ring
    simp_rw [hr]
    have h₁ : Integrable (fun a => (a i j)^2 + (a j i)^2) μ :=
      (hlp i j).integrable_sq.add (hlp j i).integrable_sq
    have h₂ : Integrable (fun a => a i j * a j i) μ := (hlp i j).integrable_mul (hlp j i)
    rw [integral_add (h₁.const_mul _) (h₂.const_mul _), integral_const_mul, integral_const_mul,
      integral_add (hlp i j).integrable_sq (hlp j i).integrable_sq, hsq, hsq, hcross]
    split <;> norm_num
  have hnorm : Continuous (fun a : Fin d → Fin d → ℝ =>
      frobInner (canonicalGaussian a) (canonicalGaussian a)) := by
    unfold frobInner canonicalGaussian
    fun_prop
  have hchange := integral_map (μ := rowNoiseLaw d) hmat.measurable.aemeasurable hnorm.aestronglyMeasurable
  rw [hmat.map_eq] at hchange
  refine hchange.symm.trans ?_
  have hi (i j : Fin d) : Integrable (fun a => canonicalGaussian a i j * canonicalGaussian a i j) μ :=
    (hm i j).integrable_mul (hm i j)
  simp_rw [frobInner_eq_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), hentry]
  simp [Finset.sum_add_distrib, haarCenter]
  ring

private theorem haar_neg_preserving (d : ℕ) :
    MeasurePreserving (fun z : RowNoise d => -z) (rowNoiseLaw d) (rowNoiseLaw d) := by
  have hn : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, by rw [gaussianReal_map_neg, neg_zero]⟩
  have hv : MeasurePreserving (fun x : Fin d → ℝ => -x) (standardPointLaw d) (standardPointLaw d) :=
    measurePreserving_pi (fun _ : Fin d => gaussianReal 0 1)
      (fun _ : Fin d => gaussianReal 0 1) (fun _ => hn)
  exact hv.prod (hv.prod (measurePreserving_pi (fun _ : Fin d => standardPointLaw d)
    (fun _ : Fin d => standardPointLaw d) (fun _ => hv)))

private theorem haar_projection_of_parts {d : ℕ} {P Q : Mat d} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) (hPQ : frobInner P Q = 0) :
    projectionEnergy 0 (P-Q) = frobInner P P := by
  unfold projectionEnergy
  simp only [stretchTrace, zero_mul, zero_smul, add_zero]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨P, hP, ?_⟩
    rw [frobInner_comm (P-Q), frobInner_sub_right, hPQ]
    ring
  · rintro q ⟨X, hX, rfl⟩
    have h := frobInner_self_nonneg (X-P)
    rw [frobInner_sub_right, frobInner_comm (X-P) X, frobInner_comm (X-P) P,
      frobInner_sub_right, frobInner_sub_right, frobInner_comm P X] at h
    rw [frobInner_comm (P-Q), frobInner_sub_right]
    linarith [frobInner_nonneg_of_posSemidef hX hQ]

private theorem haar_energy_reflection {d : ℕ} (z : RowNoise d) :
    energyRV d 0 z + energyRV d 0 (-z) = frobInner (haarMatrix z) (haarMatrix z) := by
  have hs : (haarMatrix z).IsSymm := by
    unfold haarMatrix canonicalGaussian Matrix.IsSymm
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hn : haarMatrix (-z) = -haarMatrix z := by
    change canonicalGaussian (-z.2.2) = -canonicalGaussian z.2.2
    rw [canonicalGaussian, canonicalGaussian, show Matrix.of (-z.2.2) = -(Matrix.of z.2.2) from rfl,
      Matrix.transpose_neg, ← neg_add, smul_neg]
  obtain ⟨P, Q, hP, hQ, he, hpq, _, _⟩ := haar_positive_part (haarMatrix z) hs
  have hqp : frobInner Q P = 0 := (frobInner_comm _ _).trans hpq
  rw [energyRV, energyRV, zero_div, hn, he, neg_sub, haar_projection_of_parts hP hQ hpq,
    haar_projection_of_parts hQ hP hqp, frobInner_sub_right, frobInner_comm (P-Q) P,
    frobInner_comm (P-Q) Q, frobInner_sub_right, frobInner_sub_right, hpq, hqp]
  ring

/-- The energies at opposite objectives add to the squared Frobenius norm.
Gaussian reflection symmetry therefore gives half the dimension of the
symmetric matrix space. -/
theorem statDimension_zero (d : ℕ) : statDimension d 0 = haarCenter d := by
  have hm := haar_neg_preserving d
  have hi := (energyRV_memLp d 0).integrable (by norm_num)
  have hn : Integrable (fun z => energyRV d 0 (-z)) (rowNoiseLaw d) :=
    (hm.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hneg := hm.integral_comp (MeasurableEquiv.neg (RowNoise d)).measurableEmbedding
    (energyRV d 0)
  have h := integral_add hi hn
  simp_rw [haar_energy_reflection, haar_norm_expectation, hneg] at h
  unfold statDimension
  linarith

end
end EllipsoidFitting.CriticalCLT
