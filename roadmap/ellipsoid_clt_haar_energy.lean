import roadmap.ellipsoid_clt_moment_transfer
import random_matrix.gaussian
import roadmap.ellipsoid_clt_profile

/-!
# Projection energy under trace stretch

The Gaussian PSD projection has mean squared norm d(d+1)/4. A uniform
linearization controls the effect of a trace stretch on the first two moments.
-/

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators Topology

namespace EllipsoidFitting.CriticalCLT

noncomputable section

/-! ## The deformed cone and its Gaussian projection energy -/

/-- Linear stretch along the unit trace axis, with multiplier 1+a. -/
def stretchTrace {d : ℕ} (a : ℝ) (X : Mat d) : Mat d :=
  X + (a * frobInner (traceAxis d) X) • traceAxis d

/-- Contrast feasibility for a Gaussian row after stretch by 1+t/d in the trace direction. -/
def deformedHaarProb (d m : ℕ) (t : ℝ) : ℝ :=
  commonProb (d := d) (m := m) (fun z i =>
    let H := canonicalGaussian (z i).2.2
    H + ((t/d) * frobInner (traceAxis d) H) • traceAxis d)

/-- Squared norm of the projection onto the stretched PSD cone written as a
variational supremum. At positive trace multiplier the cone is closed. -/
def projectionEnergy {d : ℕ} (a : ℝ) (H : Mat d) : ℝ :=
  sSup {q : ℝ | ∃ X : Mat d, X.PosSemidef ∧
    q = 2 * frobInner H (stretchTrace a X) - frobInner (stretchTrace a X) (stretchTrace a X)}

/-- Sum of the positive eigenvalues as support of the operator interval [0,I]. -/
def positiveTrace {d : ℕ} (H : Mat d) : ℝ :=
  sSup {q : ℝ | ∃ X : Mat d, X.PosSemidef ∧ ((1 : Mat d)-X).PosSemidef ∧ q = frobInner H X}

def projectionSlope {d : ℕ} (H : Mat d) : ℝ :=
  -(2/(d:ℝ)) * positiveTrace H * positiveTrace (-H)

def haarMatrix {d : ℕ} (z : RowNoise d) : Mat d := canonicalGaussian z.2.2

def energyRV (d : ℕ) (t : ℝ) (z : RowNoise d) : ℝ :=
  projectionEnergy (t / d) (haarMatrix z)

def statDimension (d : ℕ) (t : ℝ) : ℝ := ∫ z, energyRV d t z ∂rowNoiseLaw d

def projEnergyVar (d : ℕ) (t : ℝ) : ℝ :=
  ∫ z, (energyRV d t z - statDimension d t)^2 ∂rowNoiseLaw d

/-! ## Fourth moment of the Gaussian matrix -/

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

/-! ## Square integrability of the deformed energy and slope -/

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

private theorem positiveTrace_values_bounds {d : ℕ} (H : Mat d) :
    let S := {q : ℝ | ∃ X : Mat d, X.PosSemidef ∧ ((1 : Mat d)-X).PosSemidef ∧ q = frobInner H X}
    0 ∈ S ∧ Real.sqrt (frobInner H H * d) ∈ upperBounds S := by
  refine ⟨⟨0, PosSemidef.zero, by simpa using (PosSemidef.one (n := Fin d) (R := ℝ)), ?_⟩, ?_⟩
  · simp [frobInner]
  rintro q ⟨X, hx, h1, rfl⟩
  have hxx : frobInner X X ≤ d := by
    have h := frobInner_nonneg_of_posSemidef hx h1
    rw [frobInner_sub_right, frobInner_comm X 1, frobInner_one_left] at h
    have ht := h1.trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at ht
    linarith
  have hcs : frobInner H X ^ 2 ≤ frobInner H H * frobInner X X := by
    simpa only [Fintype.sum_prod_type, frobInner_eq_sum, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin d × Fin d => H p.1 p.2)
        (fun p => X p.1 p.2)
  exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left hxx (frobInner_self_nonneg _)))

private theorem measurable_positiveTrace (d : ℕ) :
    Measurable (fun H : Mat d => positiveTrace H) := by
  apply measurable_of_Ioi
  intro b
  have he : {H : Mat d | b < positiveTrace H} =
      ⋃ X : Mat d, ⋃ _ : X.PosSemidef, ⋃ _ : ((1 : Mat d) - X).PosSemidef, {H | b < frobInner H X} := by
    ext H
    have h := positiveTrace_values_bounds H
    rw [Set.mem_ofPred, positiveTrace, lt_csSup_iff ⟨_, h.2⟩ ⟨_, h.1⟩]
    simp [and_assoc, and_left_comm]
  change MeasurableSet {H : Mat d | b < positiveTrace H}
  rw [he]
  exact (isOpen_iUnion fun X => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (by unfold frobInner; fun_prop)).measurableSet

/-- Both trace supports are bounded by Cauchy-Schwarz on the PSD interval. -/
theorem projectionSlope_bound {d : ℕ} (hd : 0 < d) (H : Mat d) :
    ‖projectionSlope H‖ ≤ 2 * frobInner H H := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have ht (X : Mat d) :
      0 ≤ positiveTrace X ∧ positiveTrace X ≤ Real.sqrt (frobInner X X * d) := by
    have h := positiveTrace_values_bounds X
    exact ⟨le_csSup ⟨_, h.2⟩ h.1, csSup_le ⟨_, h.1⟩ h.2⟩
  have hm := ht (-H)
  rw [show frobInner (-H) (-H) = frobInner H H by simp [frobInner]] at hm
  rw [projectionSlope, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (show 0 ≤ 2 / (d : ℝ) by positivity), abs_of_nonneg (ht H).1,
    abs_of_nonneg hm.1, mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (ht H).2 hm.2 hm.1 (Real.sqrt_nonneg _)) (by positivity : 0 ≤ 2 / (d : ℝ))).trans_eq ?_
  rw [Real.mul_self_sqrt (mul_nonneg (frobInner_self_nonneg H) hp.le)]
  field_simp

/-- The slope has finite second moment under the same Gaussian norm estimate. -/
theorem projectionSlope_memLp {d : ℕ} (hd : 0 < d) :
    MemLp (fun z : RowNoise d => projectionSlope (haarMatrix z)) 2 (rowNoiseLaw d) := by
  have hm := measurable_haarMatrix d
  have ht := measurable_positiveTrace d
  refine ((haar_norm_memLp d).const_mul 2).mono' ?_ (.of_forall fun z => projectionSlope_bound hd _)
  exact ((measurable_const.mul (ht.comp hm)).mul (ht.comp hm.neg)).aestronglyMeasurable

/-! ## The positive part and its trace -/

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

/-! ## Uniform error for a stretch of the positive semidefinite cone -/

private theorem haar_frob_smul (d : ℕ) (X Y : Mat d) (c : ℝ) :
    frobInner X (c • Y) = c * frobInner X Y := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

private theorem haar_traceAxis_unit {d : ℕ} (hd : 0 < d) :
    frobInner (traceAxis d) (traceAxis d) = 1 := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  rw [traceAxis, frobInner_smul_left, haar_frob_smul, frobInner_one_left,
    Matrix.trace_one, Fintype.card_fin, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hp.le,
    inv_mul_cancel₀ hp.ne']

private theorem haar_traceAxis_sq_le {d : ℕ} (hd : 0 < d) (X : Mat d) :
    frobInner (traceAxis d) X ^ 2 ≤ frobInner X X := by
  have h := frobInner_self_nonneg (X - frobInner (traceAxis d) X • traceAxis d)
  rw [frobInner_sub_right, haar_frob_smul, frobInner_comm _ X,
    frobInner_comm (X - _) (traceAxis d), frobInner_sub_right, frobInner_sub_right,
    haar_frob_smul, haar_frob_smul, haar_traceAxis_unit hd, frobInner_comm X (traceAxis d)] at h
  linarith

/-- If y is the trace displacement after stretching, the original
displacement s contributes at most a quadratic error after paying y². -/
private theorem haar_stretch_error (a p q s y : ℝ) (ha : |a| ≤ 1/2)
    (hy : y = (1+a)*s + a*p) :
    -y^2 - 2*a*s*q ≤ a^2 * (p^2 + 8*q^2) := by
  have hc : (1/2 : ℝ) ^ 2 ≤ (1+a)^2 := by
    exact pow_le_pow_left₀ (by norm_num) (by linarith [(abs_le.mp ha).1]) _
  have hs : s^2 / 4 ≤ (y - a*p)^2 := by
    rw [hy, add_sub_cancel_right, mul_pow]
    linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg s)]
  linarith [sq_nonneg (y + a*p), sq_nonneg (s + 8*a*q)]

private def haarObjective {d : ℕ} (a : ℝ) (H X : Mat d) :=
  2 * frobInner H (stretchTrace a X) - frobInner (stretchTrace a X) (stretchTrace a X)

/-- Complete the square about the positive part P of H = P - Q. -/
private theorem haarObjective_eq {d : ℕ} (a : ℝ) (P Q X : Mat d) :
    haarObjective a (P-Q) X =
      frobInner P P - frobInner (stretchTrace a X - P) (stretchTrace a X - P)
      - 2 * frobInner Q X - 2*a*frobInner (traceAxis d) X * frobInner (traceAxis d) Q := by
  let Y := stretchTrace a X
  have he : frobInner Q Y =
      frobInner Q X + a * frobInner (traceAxis d) X * frobInner (traceAxis d) Q := by
    unfold Y stretchTrace
    rw [frobInner_add_right, haar_frob_smul, frobInner_comm Q (traceAxis d)]
  change 2 * frobInner (P-Q) Y - frobInner Y Y =
    frobInner P P - frobInner (Y-P) (Y-P) - 2 * frobInner Q X - _
  rw [frobInner_comm (P-Q) Y, frobInner_sub_right, frobInner_comm Y Q, he,
    frobInner_sub_right, frobInner_comm (Y-P) Y, frobInner_comm (Y-P) P,
    frobInner_sub_right, frobInner_sub_right, frobInner_comm P Y]
  ring

private theorem haar_norm_decomp {d : ℕ} (P Q : Mat d) (hPQ : frobInner P Q = 0) :
    frobInner (P-Q) (P-Q) = frobInner P P + frobInner Q Q := by
  rw [frobInner_sub_right, frobInner_comm (P-Q) P, frobInner_comm (P-Q) Q,
    frobInner_sub_right, frobInner_sub_right, frobInner_comm Q P, hPQ]
  ring

private theorem haarObjective_le {d : ℕ} (hd : 0 < d) (P Q X : Mat d)
    (hQ : Q.PosSemidef) (hX : X.PosSemidef) (hPQ : frobInner P Q = 0)
    (a : ℝ) (ha : |a| ≤ 1/2) :
    haarObjective a (P-Q) X ≤ frobInner P P -
      2*a*frobInner (traceAxis d) P * frobInner (traceAxis d) Q +
      112*a^2*frobInner (P-Q) (P-Q) := by
  let p := frobInner (traceAxis d) P
  let q := frobInner (traceAxis d) Q
  let x := frobInner (traceAxis d) X
  let Y := stretchTrace a X - P
  have hy : frobInner (traceAxis d) Y = (1+a)*(x-p) + a*p := by
    unfold Y x p
    rw [stretchTrace, frobInner_sub_right, frobInner_add_right,
      haar_frob_smul, haar_traceAxis_unit hd]
    ring
  have hb : p^2 + 8*q^2 ≤ 112*frobInner (P-Q) (P-Q) := by
    rw [haar_norm_decomp P Q hPQ]
    unfold p q
    linarith [haar_traceAxis_sq_le hd P, haar_traceAxis_sq_le hd Q,
      frobInner_self_nonneg P, frobInner_self_nonneg Q]
  rw [haarObjective_eq]
  have hs := haar_stretch_error a p q (x-p) _ ha hy
  have hc := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
  have hY := haar_traceAxis_sq_le hd Y
  dsimp only [p, q, x, Y] at hs hc hY
  linarith [frobInner_nonneg_of_posSemidef hQ hX]

private theorem haarObjective_at_pos {d : ℕ} (hd : 0 < d) (P Q : Mat d)
    (hPQ : frobInner P Q = 0) (a : ℝ) :
    haarObjective a (P-Q) P = frobInner P P -
      2*a*frobInner (traceAxis d) P * frobInner (traceAxis d) Q -
      a^2 * frobInner (traceAxis d) P ^ 2 := by
  rw [haarObjective_eq, stretchTrace, add_sub_cancel_left, frobInner_smul_left,
    haar_frob_smul, haar_traceAxis_unit hd, frobInner_comm Q P, hPQ]
  ring

private theorem haarEnergy_expansion {d : ℕ} (hd : 0 < d) (P Q : Mat d)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hPQ : frobInner P Q = 0)
    (a : ℝ) (ha : |a| ≤ 1/2) :
    |projectionEnergy a (P-Q) - frobInner P P +
      2*a*frobInner (traceAxis d) P * frobInner (traceAxis d) Q| ≤
      112*a^2*frobInner (P-Q) (P-Q) := by
  let S := {z : ℝ | ∃ X : Mat d, X.PosSemidef ∧ z = haarObjective a (P-Q) X}
  have hp : haarObjective a (P-Q) P ∈ S := ⟨P, hP, rfl⟩
  have hu : frobInner P P - 2*a*frobInner (traceAxis d) P * frobInner (traceAxis d) Q +
      112*a^2*frobInner (P-Q) (P-Q) ∈ upperBounds S := by
    rintro z ⟨X, hX, rfl⟩
    exact haarObjective_le hd P Q X hQ hX hPQ a ha
  have hlo := le_csSup ⟨_, hu⟩ hp
  rw [haarObjective_at_pos hd P Q hPQ] at hlo
  have hnorm : frobInner (traceAxis d) P ^ 2 ≤ 112 * frobInner (P-Q) (P-Q) := by
    rw [haar_norm_decomp P Q hPQ]
    linarith [haar_traceAxis_sq_le hd P, frobInner_self_nonneg P, frobInner_self_nonneg Q]
  rw [show projectionEnergy a (P-Q) = sSup S from rfl, abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hnorm (sq_nonneg a)]
  · linarith [csSup_le ⟨_, hp⟩ hu]

/-- Stretch the PSD projection as a lower test and bound the error of
any competitor by completing the square in the trace direction. -/
theorem projectionEnergy_linearization {d : ℕ} (hd : 0 < d) (H : Mat d) (hH : H.IsSymm) (a : ℝ) (ha : |a| ≤ 1/2) :
    |projectionEnergy a H - projectionEnergy 0 H - a * projectionSlope H| ≤
      112 * a^2 * frobInner H H := by
  obtain ⟨P, Q, hP, hQ, rfl, hPQ, hpos, hneg⟩ := haar_positive_part H hH
  have h0 := haarEnergy_expansion hd P Q hP hQ hPQ 0 (by norm_num)
  have hz : projectionEnergy 0 (P-Q) = frobInner P P := by
    simpa [sub_eq_zero] using h0
  have hs : projectionSlope (P-Q) =
      -2 * frobInner (traceAxis d) P * frobInner (traceAxis d) Q := by
    rw [projectionSlope, hpos, hneg, traceAxis, frobInner_smul_left, frobInner_smul_left,
      frobInner_one_left, frobInner_one_left]
    have he : (Real.sqrt (d : ℝ))⁻¹ ^ 2 = (d : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [div_eq_mul_inv, ← he]
    ring
  rw [hz, hs, show ∀ x y : ℝ, a * (-2*x*y) = -(2*a*x*y) from by intros; ring, sub_neg_eq_add]
  exact haarEnergy_expansion hd P Q hP hQ hPQ a ha

/-! ## The unperturbed mean from self-duality -/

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

/-! ## Displacement of the projection energy -/

private theorem scaled_remainder_sq {x y p n t D : ℝ}
    (h : |y - x - t / D * p| ≤ 112 * (t / D)^2 * n) :
    ((y-x)/D - -kappa*t)^2 ≤ 2*t^2 * (p/D^2 + kappa)^2 +
      (2*(112*t^2)^2 / D^6) * n^2 := by
  have hr : ((y - x - t / D * p) / D)^2 ≤ ((112 * (t / D)^2 * n) / D)^2 := by
    apply sq_le_sq.mpr
    rw [abs_div, abs_div]
    exact div_le_div_of_nonneg_right (h.trans (le_abs_self _)) (abs_nonneg _)
  have he : (y-x)/D - -kappa*t = t * (p/D^2 + kappa) + (y-x-t/D*p)/D := by ring
  rw [he]
  refine le_trans (b := 2 * (t * (p/D^2+kappa))^2 + 2 * ((y-x-t/D*p)/D)^2) ?_ ?_
  · nlinarith only [sq_nonneg (t * (p/D^2+kappa) - (y-x-t/D*p)/D)]
  · refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
    ring

/-- The rescaled displacement differs from the predicted constant by a term
vanishing in mean square. The second order remainder costs O(d⁻²) in this bound. -/
theorem deformation_error (t : ℝ)
    (hB : Tendsto (fun d : ℕ => ∫ z : RowNoise d,
      (projectionSlope (haarMatrix z)/(d:ℝ)^2 + kappa)^2 ∂rowNoiseLaw d) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => ∫ z, ((energyRV d t z - energyRV d 0 z) / (d:ℝ) - -kappa*t)^2
      ∂rowNoiseLaw d) atTop (𝓝 0) := by
  have hs : Tendsto (fun d : ℕ => 1/(d:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have ht := (hB.const_mul (2*t^2)).add ((hs.pow 2).const_mul (6*(112*t^2)^2))
  norm_num only [mul_zero, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun d => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * |t|)] with d hd ht
  have hp : (0:ℝ) < d := by positivity
  have ha : |t / d| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith
  let A := 2 * t^2
  let B := 2 * (112*t^2)^2 / (d:ℝ)^6
  have hi : Integrable (fun z : RowNoise d =>
      A * (projectionSlope (haarMatrix z)/(d:ℝ)^2 + kappa)^2) (rowNoiseLaw d) := by
    simp only [div_eq_mul_inv]
    exact (((projectionSlope_memLp hd).mul_const ((d:ℝ)^2)⁻¹).add (memLp_const kappa)).integrable_sq.const_mul A
  have hj : Integrable (fun z : RowNoise d =>
      B * (frobInner (haarMatrix z) (haarMatrix z))^2) (rowNoiseLaw d) :=
    (haar_norm_memLp d).integrable_sq.const_mul B
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (hi.add hj) (.of_forall fun z => ?_)) ?_
  · have hsym : (haarMatrix z).IsSymm := by
      unfold haarMatrix canonicalGaussian Matrix.IsSymm
      rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
    simp only [energyRV, zero_div, Pi.add_apply]
    exact scaled_remainder_sq (D := d) (projectionEnergy_linearization hd (haarMatrix z) hsym _ ha)
  · simp only [Pi.add_apply]
    rw [integral_add hi hj, integral_const_mul, integral_const_mul]
    apply add_le_add (le_refl _)
    refine (mul_le_mul_of_nonneg_left (haar_norm_fourth d) (show 0 ≤ B by unfold B; positivity)).trans_eq ?_
    unfold B
    field_simp
    ring

/-- Transfer the L² displacement by a deterministic constant to the mean. Subtracting
the means removes that displacement from the variance on the d² scale. The Gaussian
fourth moment of the Frobenius norm bounds the remainder from linearization. -/
theorem deformed_energy_moments_of_limits (t : ℝ)
    (hslope : Tendsto (fun d : ℕ => ∫ z : RowNoise d,
      (projectionSlope (haarMatrix z)/(d:ℝ)^2 + kappa)^2 ∂rowNoiseLaw d) atTop (𝓝 0))
    (hvar : Tendsto (fun d : ℕ => projEnergyVar d 0 / (d:ℝ)^2)
      atTop (𝓝 (sigmaSq + 1/2))) :
    Tendsto (fun d : ℕ => (statDimension d t - haarCenter d) / (d:ℝ))
      atTop (𝓝 (-kappa*t)) ∧
    Tendsto (fun d : ℕ => projEnergyVar d t / (d:ℝ)^2)
      atTop (𝓝 (sigmaSq + 1/2)) := by
  have herr := deformation_error t hslope
  obtain ⟨hμ, hv⟩ := mean_variance_transfer rowNoiseLaw (fun d => energyRV d 0)
    (fun d => energyRV d t) (fun d => energyRV_memLp d 0) (fun d => energyRV_memLp d t)
    herr hvar
  refine ⟨?_, hv⟩
  simpa only [← statDimension_zero, statDimension] using hμ

end
end EllipsoidFitting.CriticalCLT
