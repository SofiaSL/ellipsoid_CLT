import model.invariance
import random_matrix.poly_null

/-!
# Probability spaces for the ellipsoid critical-window CLT

This module constructs all row ensembles on one product of independent standard Gaussians and
identifies the all-rank-one endpoint with the repository's fitting probability. The rank-one
normalization is `(ggᵀ − I)/√2`. In the one-independent-radius surrogate, only the angular
scale uses a second Gaussian vector. The common-level event is invariant under common translation
of the rows and common nonzero scaling. The original affine level equals one after rescaling a
positive common measurement. This last positivity requires a spanning sample.

The three sections specify row laws, contrast events and the scale bridge to `fitProb`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal BigOperators NNReal

namespace EllipsoidFitting.CriticalCLT

/-! ## Gaussian inputs and matrix features -/

/-- Independent standard normal coordinates on one vector. -/
def standardPointLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

/-- Two Gaussian vectors for the radii and an independent array for the angular matrix. -/
abbrev RowNoise (d : ℕ) := (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → Fin d → ℝ))

/-- All entries of the raw matrix are independent, including entries on opposite sides of its
diagonal. The symmetric projection is performed after sampling. -/
def rowNoiseLaw (d : ℕ) : Measure (RowNoise d) :=
  let γ := standardPointLaw d
  (γ.prod (γ.prod (Measure.pi fun _ : Fin d => γ)))

instance (d : ℕ) : IsProbabilityMeasure (standardPointLaw d) := by
  unfold standardPointLaw
  infer_instance

instance (d : ℕ) : IsProbabilityMeasure (rowNoiseLaw d) := by
  unfold rowNoiseLaw
  infer_instance

/-- Product across rows, also for hybrid experiments. -/
def noiseLaw (d m : ℕ) : Measure (Fin m → RowNoise d) :=
  Measure.pi fun _ : Fin m => rowNoiseLaw d

instance (d m : ℕ) : IsProbabilityMeasure (noiseLaw d m) := by
  unfold noiseLaw
  infer_instance

/-- Squared length of an unscaled standard Gaussian point has chi-square law on `d` degrees of
freedom. -/
def radiusSq {d : ℕ} (g : Fin d → ℝ) : ℝ := ∑ j, g j ^ 2

/-- Trace coordinate of the centered rank-one matrix in the unit Frobenius trace direction. -/
def traceCoordinate (d : ℕ) (R : ℝ) : ℝ := (R - d) / Real.sqrt (2 * d)

/-- Unit vector along the identity for positive dimension. -/
def traceAxis (d : ℕ) : Mat d := (Real.sqrt (d : ℝ))⁻¹ • (1 : Mat d)

/-- Frobenius-orthogonal projection of an iid standard normal array onto symmetric matrices.
The diagonal variance is 1 and each off-diagonal variance is 1/2. -/
def canonicalGaussian {d : ℕ} (a : Fin d → Fin d → ℝ) : Mat d :=
  (2 : ℝ)⁻¹ • (Matrix.of a + (Matrix.of a)ᵀ)

/-- Projection of the symmetric Gaussian onto its trace-zero subspace. -/
def tracelessGaussian {d : ℕ} (a : Fin d → Fin d → ℝ) : Mat d :=
  let H := canonicalGaussian a
  H - (H.trace / d) • (1 : Mat d)

/-- The original centered feature, exactly normalized to identity feature covariance. -/
def rankOneRow {d : ℕ} (g : Fin d → ℝ) : Mat d :=
  (Real.sqrt 2)⁻¹ • (vecMulVec g g - (1 : Mat d))

/-- Gaussian-angular model retaining both copies of the same radial factor. -/
def fullRadialScale (d : ℕ) (R : ℝ) : ℝ := R / Real.sqrt ((d : ℝ) * (d + 2))

/-- Gaussian-angular model with one length replaced by an independent length. -/
def oneLegScale (d : ℕ) (R R' : ℝ) : ℝ := Real.sqrt (R * R') / d

def fullRadialRow {d : ℕ} (z : RowNoise d) : Mat d :=
  traceCoordinate d (radiusSq z.1) • traceAxis d +
    fullRadialScale d (radiusSq z.1) • tracelessGaussian z.2.2

def oneLegRow {d : ℕ} (z : RowNoise d) : Mat d :=
  traceCoordinate d (radiusSq z.1) • traceAxis d +
    oneLegScale d (radiusSq z.1) (radiusSq z.2.1) • tracelessGaussian z.2.2

/-- Unit-sphere angular feature in the true decomposition. Defined everywhere by Lean's
zero-inverse convention; the formula is used for positive radii. -/
def angularRow {d : ℕ} (g : Fin d → ℝ) : Mat d :=
  Real.sqrt ((d : ℝ) * (d + 2) / 2) •
    ((radiusSq g)⁻¹ • vecMulVec g g - (d : ℝ)⁻¹ • (1 : Mat d))

/-- Exact radial/angular decomposition on nonzero samples. -/
theorem rankOneRow_decompose {d : ℕ} (hd : 0 < d) (g : Fin d → ℝ) (hR : 0 < radiusSq g) :
    rankOneRow g = traceCoordinate d (radiusSq g) • traceAxis d +
      fullRadialScale d (radiusSq g) • angularRow g := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  let R := radiusSq g
  have hR' : 0 < R := hR
  have hs : Real.sqrt ((d : ℝ) * (d + 2) / 2) = Real.sqrt ((d : ℝ) * (d + 2)) / Real.sqrt 2 := by
    rw [Real.sqrt_div (by positivity)]
  have ht : Real.sqrt (2 * (d : ℝ)) = Real.sqrt 2 * Real.sqrt d := by
    rw [Real.sqrt_mul (by positivity)]
  have hscale : fullRadialScale d R * Real.sqrt ((d : ℝ) * (d + 2) / 2) = R / Real.sqrt 2 := by
    rw [hs, fullRadialScale]
    field_simp
  have htrace : traceCoordinate d R * (Real.sqrt (d : ℝ))⁻¹ = (R - d) / (Real.sqrt 2 * d) := by
    rw [traceCoordinate, ht]
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  unfold rankOneRow traceAxis angularRow
  change _ = traceCoordinate d R • _ + fullRadialScale d R • _
  rw [smul_smul, smul_smul, hscale, htrace]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  change _ = _ + _ * (R⁻¹ * _ - _)
  field_simp
  ring

set_option maxHeartbeats 4000000 in
/-- The conditional Gaussian angular law is canonical on the traceless space: every linear
probe is normal with zero mean and variance equal to its squared Frobenius norm. This statement
also identifies the joint Gaussian law by applying it to every linear combination of probes. -/
theorem tracelessGaussian_probe_law {d : ℕ} (A : Mat d) (hs : A.IsSymm) (ht : A.trace = 0) :
    (rowNoiseLaw d).map (fun z => frobInner (tracelessGaussian z.2.2) A) =
      gaussianReal 0 ⟨frobInner A A, frobInner_self_nonneg A⟩ := by
  let Ω := Fin d → Fin d → ℝ
  let E := EuclideanSpace ℝ (Fin d × Fin d)
  let π : Measure Ω := Measure.pi fun _ : Fin d => standardPointLaw d
  let e : Ω → E := fun a => toLp 2 (fun p : Fin d × Fin d => a p.1 p.2)
  let probe : Ω → ℝ := fun a => frobInner (tracelessGaussian a) A
  have hprobe (a : Ω) : probe a = ∑ i, ∑ j, a i j * A i j := by
    dsimp [probe]
    rw [tracelessGaussian, frobInner_comm (_ : Mat d) A, frobInner_sub_right]
    have hzero : frobInner A (((canonicalGaussian a).trace / (d : ℝ)) • (1 : Mat d)) = 0 := by
      rw [frobInner_comm A _, frobInner_smul_left, frobInner_one_left, ht, mul_zero]
    rw [hzero, sub_zero, frobInner_comm]
    unfold canonicalGaussian
    rw [frobInner_eq_sum]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      smul_eq_mul, Matrix.of_apply]
    have hswap : (∑ i, ∑ j, (2 : ℝ)⁻¹ * a j i * A i j) =
        ∑ i, ∑ j, (2 : ℝ)⁻¹ * a i j * A i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hs.apply]
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    rw [hswap]
    ring_nf
    simp_rw [← Finset.sum_mul]
    norm_num
    ring
  have hp (i j : Fin d) : MeasurePreserving (fun a : Ω => a i j) π (gaussianReal 0 1) := by
    have hout : MeasurePreserving (fun a : Ω => a i) π (standardPointLaw d) :=
      measurePreserving_eval (fun _ : Fin d => standardPointLaw d) i
    have hin : MeasurePreserving (fun g : Fin d → ℝ => g j) (standardPointLaw d)
        (gaussianReal 0 1) := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j
    exact hin.comp hout
  have hmem (i j : Fin d) : MemLp (fun a : Ω => a i j * A i j) 2 π := by
    have h := (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).mul_const (A i j)
    simpa [Function.comp_def] using h.comp_measurePreserving (hp i j)
  have hint (i j : Fin d) : Integrable (fun a : Ω => a i j * A i j) π :=
    (hmem i j).integrable (by norm_num)
  have hmean : (∫ a, probe a ∂π) = 0 := by
    simp_rw [hprobe]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_finsetSum _ (fun j _ => hint i j)]
    apply Finset.sum_eq_zero
    intro j _
    calc
      _ = ∫ x : ℝ, x * A i j ∂gaussianReal 0 1 := by
        rw [← (hp i j).map_eq]
        exact (integral_map (f := fun x : ℝ => x * A i j)
          (hp i j).measurable.aemeasurable (by fun_prop)).symm
      _ = 0 := by rw [integral_mul_const, integral_id_gaussianReal, zero_mul]
  have hmemRow (i j : Fin d) : MemLp (fun a : Fin d → ℝ => a j * A i j) 2
      (standardPointLaw d) := by
    have h := (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).mul_const (A i j)
    simpa [Function.comp_def, standardPointLaw] using h.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j)
  have hmemScalar (i j : Fin d) : MemLp (fun x : ℝ => x * A i j) 2 (gaussianReal 0 1) :=
    IsGaussian.memLp_two_id.mul_const _
  have hvar : Var[probe; π] = frobInner A A := by
    rw [show probe = (fun a : Ω => ∑ i, ∑ j, a i j * A i j) from funext hprobe]
    dsimp only [π]
    rw [show (fun a : Ω => ∑ i, ∑ j, a i j * A i j) =
      (∑ i, fun a : Ω => ∑ j, a i j * A i j) by funext a; simp]
    rw [variance_sum_pi (μ := fun _ : Fin d => standardPointLaw d)
      (X := fun i a => ∑ j, a j * A i j) (fun i => memLp_finsetSum _ (fun j _ => hmemRow i j))]
    rw [frobInner_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [standardPointLaw]
    rw [show (fun a : Fin d → ℝ => ∑ j, a j * A i j) =
      (∑ j, fun a : Fin d → ℝ => a j * A i j) by funext a; simp]
    rw [variance_sum_pi (μ := fun _ : Fin d => gaussianReal 0 1)
      (X := fun j x => x * A i j) (fun j => hmemScalar i j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [variance_mul_const, variance_fun_id_gaussianReal, pow_two]
    norm_num
  let u : E →ₗ[ℝ] (Fin d × Fin d → ℝ) :=
    WithLp.linearEquiv 2 ℝ (Fin d × Fin d → ℝ)
  let eL : E →ₗ[ℝ] ℝ := ∑ i, ∑ j, A i j •
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d × Fin d => ℝ) (i, j)).comp u
  let L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap eL
  have he : Measurable e := by dsimp [e]; fun_prop
  have hcurry : (Measure.pi fun _ : Fin d × Fin d => gaussianReal 0 1).map
      (MeasurableEquiv.curry (Fin d) (Fin d) ℝ) = π := by
    have h := Measure.infinitePi_map_curry
      (fun (_ : Fin d) (_ : Fin d) => gaussianReal 0 1)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  have hT : π.map e = stdGaussian E := by
    rw [← hcurry, Measure.map_map he (MeasurableEquiv.curry (Fin d) (Fin d) ℝ).measurable]
    rw [show e ∘ MeasurableEquiv.curry (Fin d) (Fin d) ℝ =
      (fun a : Fin d × Fin d → ℝ => toLp 2 a) from rfl]
    exact map_pi_eq_stdGaussian
  have hgauss := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) L
  rw [← hT, Measure.map_map (by fun_prop) he] at hgauss
  have hcomp : L ∘ e = probe := by
    funext a
    rw [hprobe]
    simp [L, eL, u, e, LinearMap.comp_apply, WithLp.linearEquiv, mul_comm]
  rw [hcomp, integral_map he.aemeasurable (by fun_prop),
    variance_map (by fun_prop) he.aemeasurable] at hgauss
  have hLe : (fun x => L (e x)) = probe := by
    funext x
    exact congrFun hcomp x
  rw [hLe, hmean, hcomp, hvar] at hgauss
  have hang : (rowNoiseLaw d).map (fun z => z.2.2) = π := by
    calc
      _ = ((rowNoiseLaw d).map Prod.snd).map Prod.snd := by
        symm
        apply Measure.map_map <;> fun_prop
      _ = π := by simp [rowNoiseLaw, π]
  have hpme : Measurable probe := by
    rw [show probe = (fun a : Ω => ∑ i, ∑ j, a i j * A i j) from funext hprobe]
    fun_prop
  have hfinal : (rowNoiseLaw d).map (fun z => probe z.2.2) = π.map probe := by
    rw [← hang, Measure.map_map hpme (by fun_prop)]
    rfl
  change (rowNoiseLaw d).map (fun z => probe z.2.2) = _
  have hv : (frobInner A A).toNNReal = ⟨frobInner A A, frobInner_self_nonneg A⟩ := by
    ext
    exact max_eq_left (frobInner_self_nonneg A)
  rw [hfinal, ← hv]
  exact hgauss

/-- The surrogate preserves the exact trace law and unconditional covariance. The radial weight
has second moment one for every positive dimension. -/
theorem oneLegScale_secondMoment {d : ℕ} (hd : 0 < d) :
    (∫ z : RowNoise d, (oneLegScale d (radiusSq z.1) (radiusSq z.2.1)) ^ 2 ∂rowNoiseLaw d)
      = 1 := by
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow'
    simpa [norm_pow] using h
  have hmoment : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    simpa only [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
      sub_zero, NNReal.coe_one] using (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  have hradius : (∫ g, radiusSq g ∂standardPointLaw d) = (d : ℝ) := by
    unfold radiusSq standardPointLaw
    rw [integral_finsetSum]
    · simp_rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1)
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2) (gaussianReal 0 1))]
      simp [hmoment]
    · intro i _
      exact integrable_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) hsq
  have hsquare (g g' : Fin d → ℝ) :
      (oneLegScale d (radiusSq g) (radiusSq g')) ^ 2 =
        radiusSq g * (radiusSq g' * ((d : ℝ) ^ 2)⁻¹) := by
    have hR : 0 ≤ radiusSq g := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hR' : 0 ≤ radiusSq g' := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [oneLegScale, div_pow, Real.sq_sqrt (mul_nonneg hR hR')]
    ring
  simp_rw [hsquare]
  simp only [rowNoiseLaw]
  rw [integral_prod_mul (fun g : Fin d → ℝ => radiusSq g)
    (fun q : (Fin d → ℝ) × (Fin d → Fin d → ℝ) =>
      radiusSq q.1 * ((d : ℝ) ^ 2)⁻¹)]
  rw [integral_prod_mul (fun g : Fin d → ℝ => radiusSq g)
    (fun _ : Fin d → Fin d → ℝ => ((d : ℝ) ^ 2)⁻¹)]
  simp only [hradius, integral_const]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp
  field_simp

/-! ## The conic event and the coupled sequence of row replacements -/

/-- A single nonzero PSD witness has a common (unconstrained) measurement. Equivalently it
annihilates every row difference. The zero witness must be excluded. -/
def commonLevel {d m : ℕ} (B : Fin m → Mat d) : Prop :=
  ∃ X : Mat d, X.PosSemidef ∧ X ≠ 0 ∧ ∃ b : ℝ, ∀ i, frobInner (B i) X = b

/-- Use trace one for conic witnesses. This gives a compact witness set in finite dimension. -/
theorem commonLevel_iff_trace_one {d m : ℕ} (B : Fin m → Mat d) :
    commonLevel B ↔ ∃ X : Mat d, X.PosSemidef ∧ X.trace = 1 ∧
      ∀ i j, frobInner (B i) X = frobInner (B j) X := by
  constructor
  · rintro ⟨X, hX, hx, b, h⟩
    have htr : 0 < X.trace := lt_of_le_of_ne hX.trace_nonneg (Ne.symm (mt hX.trace_eq_zero_iff.mp hx))
    refine ⟨X.trace⁻¹ • X, hX.smul (inv_nonneg.mpr htr.le), ?_, ?_⟩
    · simp [Matrix.trace_smul, htr.ne']
    · intro i j
      rw [frobInner_comm (B i), frobInner_comm (B j), frobInner_smul_left,
        frobInner_smul_left, frobInner_comm X (B i), frobInner_comm X (B j), h i, h j]
  · rintro ⟨X, hX, htr, h⟩
    have hx : X ≠ 0 := by rintro rfl; simp at htr
    by_cases hm : Nonempty (Fin m)
    · obtain ⟨j⟩ := hm
      exact ⟨X, hX, hx, frobInner (B j) X, fun i => h i j⟩
    · exact ⟨X, hX, hx, 0, fun i => (hm ⟨i⟩).elim⟩

/-- Compactness of the trace-one PSD slice, and closedness of the pairwise equations,
give a Borel set in the matrix coefficients. -/
theorem measurableSet_commonLevel (d m : ℕ) :
    MeasurableSet {B : Fin m → Mat d | commonLevel B} := by
  letI : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let C : Set ((Fin m → Mat d) × Mat d) :=
    {z | z.2.PosSemidef} ∩ {z | z.2.trace = 1} ∩
      ⋂ i, ⋂ j, {z | frobInner (z.1 i) z.2 = frobInner (z.1 j) z.2}
  have hclosed : IsClosed C := by
    have hpair (i : Fin m) : Continuous
        (fun z : (Fin m → Mat d) × Mat d => frobInner (z.1 i) z.2) := by
      simp only [frobInner_eq_sum]
      fun_prop
    exact ((isClosed_setOfPred_posSemidef.preimage continuous_snd).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hpair i) (hpair j))
  have hset : {B : Fin m → Mat d | commonLevel B} = Prod.fst '' C := by
    ext B
    simp only [Set.mem_ofPred_eq, commonLevel_iff_trace_one, Set.mem_image, C, Set.mem_inter_iff,
      Set.mem_iInter, Prod.exists]
    constructor
    · rintro ⟨X, hX, ht, h⟩
      exact ⟨B, X, ⟨⟨hX, ht⟩, h⟩, rfl⟩
    · rintro ⟨_, X, ⟨⟨hX, ht⟩, h⟩, rfl⟩
      exact ⟨X, hX, ht, h⟩
  rw [hset]
  obtain ⟨K, hK, e⟩ :=
    (isSigmaCompact_univ.of_isClosed_subset hclosed (Set.subset_univ C)).image continuous_fst
  rw [← e]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- Contrasts use the rank-one rows for indices below `k`, and the one-leg proxy thereafter. -/
def hybridRows {d m : ℕ} (z : Fin m → RowNoise d) (k : ℕ) : Fin m → Mat d :=
  fun i => if i.val < k then rankOneRow (z i).1 else oneLegRow (z i)

/-- Probability of the conic event for any specified assembly of the independent input rows. -/
def commonProb {d m : ℕ} (rows : (Fin m → RowNoise d) → Fin m → Mat d) : ℝ :=
  ((noiseLaw d m) {z | commonLevel (rows z)}).toReal

/-- Measurability of the common-level event at any fixed hybrid index. -/
theorem measurableSet_hybridCommonLevel (d n k : ℕ) :
    MeasurableSet {z : Fin n → RowNoise d | commonLevel (hybridRows z k)} := by
  let _ : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  apply (measurableSet_commonLevel d n).preimage
  apply Continuous.measurable
  apply continuous_pi
  intro j
  unfold hybridRows
  split_ifs <;> fun_prop [rankOneRow, oneLegRow, traceAxis, oneLegScale, traceCoordinate,
    tracelessGaussian, canonicalGaussian, radiusSq, Matrix.vecMulVec]

def hybridProb (d m k : ℕ) : ℝ := commonProb (d := d) (m := m) (fun z => hybridRows z k)

def oneLegProb (d m : ℕ) : ℝ := commonProb (d := d) (m := m) (fun z i => oneLegRow (z i))

def fullRadialProb (d m : ℕ) : ℝ := commonProb (d := d) (m := m) (fun z i => fullRadialRow (z i))

def haarProb (d m : ℕ) : ℝ := commonProb (d := d) (m := m) (fun z i => canonicalGaussian (z i).2.2)

/-- The exact true probability from the production model, in real coordinates. -/
def actualProb (d m : ℕ) : ℝ := (fitProb d m).toReal

theorem hybridProb_zero (d m : ℕ) : hybridProb d m 0 = oneLegProb d m := by
  apply congrArg (commonProb (d := d) (m := m))
  funext z i
  exact ite_eq_right (Nat.not_lt_zero i.val)

/-! ## Positive common level and the fitting probability -/

/-- Evaluation of a centered row on a witness before rescaling to level one. -/
theorem rankOne_evaluation {d : ℕ} (g : Fin d → ℝ) (X : Mat d) :
    frobInner (rankOneRow g) X = (Real.sqrt 2)⁻¹ * (g ⬝ᵥ (X *ᵥ g) - X.trace) := by
  rw [rankOneRow, frobInner_smul_left, frobInner_comm, frobInner_sub_right,
    frobInner_one_right, frobInner_eq_sum]
  simp only [vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  simp only [mul_comm, mul_left_comm]

/-- A full-span Gaussian cloud forces the common *uncentered* quadratic measurement to be
positive for a nonzero PSD witness. In the converse, use the fitting witness itself. -/
theorem rankOne_commonLevel_iff_fit {d m : ℕ} (hd : 0 < d) (hm : d ≤ m)
    (g : Fin m → Fin d → ℝ) (hspan : Submodule.span ℝ (Set.range g) = ⊤) :
    commonLevel (fun i => rankOneRow (g i)) ↔ HasEllipsoidFit g := by
  let j : Fin m := ⟨0, lt_of_lt_of_le hd hm⟩
  constructor
  · rintro ⟨X, hX, hx, b, h⟩
    let t := g j ⬝ᵥ (X *ᵥ g j)
    have heq (i : Fin m) : g i ⬝ᵥ (X *ᵥ g i) = t := by
      have hij := (h i).trans (h j).symm
      rw [rankOne_evaluation, rankOne_evaluation] at hij
      exact sub_left_inj.mp (mul_left_cancel₀ (inv_ne_zero (by positivity)) hij)
    have ht : 0 < t := by
      have hnonneg : 0 ≤ t := by simpa [t] using hX.dotProduct_mulVec_nonneg (g j)
      apply lt_of_le_of_ne hnonneg
      intro hzero
      have hker : Submodule.span ℝ (Set.range g) ≤ LinearMap.ker X.mulVecLin := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        apply hX.dotProduct_mulVec_zero_iff.mp
        simpa only [star_trivial, heq] using hzero.symm
      rw [hspan] at hker
      apply hx
      apply Matrix.mulVec_injective
      funext x
      have hz : X *ᵥ x = 0 := hker (Submodule.mem_top (R := ℝ) (x := x))
      simpa using hz
    refine ⟨t⁻¹ • X, hX.smul (inv_nonneg.mpr ht.le), fun i => ?_⟩
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, heq, inv_mul_cancel₀ ht.ne']
  · rintro ⟨X, hX, h⟩
    refine ⟨X, hX, ?_, (Real.sqrt 2)⁻¹ * (1 - X.trace), fun i => by rw [rankOne_evaluation, h i]⟩
    rintro rfl
    simpa using h j

/-- The auxiliary lengths and angular arrays disappear under projection to the true cloud. -/
theorem noiseLaw_fst (d m : ℕ) :
    (noiseLaw d m).map (fun z i => (z i).1) = Measure.pi fun _ : Fin m => standardPointLaw d := by
  unfold noiseLaw
  rw [Measure.pi_map_pi (f := fun _ : Fin m => (Prod.fst : RowNoise d → _))
    (fun _ => measurable_fst.aemeasurable)]
  congr 1
  funext i
  simp [rowNoiseLaw]

/-- The first `d` rows of a standard Gaussian cloud span almost surely, by the nonvanishing of
their determinant outside a null algebraic set. -/
theorem ae_noise_spans {d m : ℕ} (hd : 0 < d) (hm : d ≤ m) :
    ∀ᵐ z ∂noiseLaw d m, Submodule.span ℝ (Set.range (fun i => (z i).1)) = ⊤ := by
  letI : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let e : Fin d → Fin m := Fin.castLE hm
  let P : MvPolynomial (Fin m × Fin d) ℝ :=
    (Matrix.of fun i j : Fin d => MvPolynomial.X (e i, j)).det
  have heval (v : Fin m → Fin d → ℝ) :
      MvPolynomial.eval (fun p : Fin m × Fin d => v p.1 p.2) P =
        (Matrix.of fun i j : Fin d => v (e i) j).det := by
    dsimp only [P]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp
  have hP : P ≠ 0 := by
    let v : Fin m × Fin d → ℝ := fun p =>
      if h : p.1.val < d then (1 : Mat d) ⟨p.1.val, h⟩ p.2 else 0
    have hi := heval (fun i j => v (i, j))
    have hv : (Matrix.of fun i j : Fin d => v (e i, j)) = (1 : Mat d) := by
      ext i j
      simp [v, e, Fin.castLE]
    intro hp
    rw [hp, map_zero, hv] at hi
    simp at hi
  have hcurry : (Measure.pi fun _ : Fin m × Fin d => gaussianReal 0 1).map
      (MeasurableEquiv.curry (Fin m) (Fin d) ℝ) =
        Measure.pi fun _ : Fin m => standardPointLaw d := by
    have h := Measure.infinitePi_map_curry
      (fun (_ : Fin m) (_ : Fin d) => gaussianReal 0 1)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  have hnullCloud : (Measure.pi fun _ : Fin m => standardPointLaw d)
      {v | (Matrix.of fun i j : Fin d => v (e i) j).det = 0} = 0 := by
    rw [← hcurry, MeasurableEquiv.map_apply]
    have hset : (MeasurableEquiv.curry (Fin m) (Fin d) ℝ) ⁻¹'
        {v | (Matrix.of fun i j : Fin d => v (e i) j).det = 0} =
        {x : Fin m × Fin d → ℝ | MvPolynomial.eval x P = 0} := by
      ext x
      change (Matrix.of fun i j : Fin d => Function.curry x (e i) j).det = 0 ↔ _
      rw [← heval (Function.curry x)]
      rfl
    rw [hset]
    exact MvPolynomial.measure_pi_zeroSet_eq_zero (gaussianReal 0 1) P hP
  have hnull : (noiseLaw d m)
      {z | (Matrix.of fun i j : Fin d => (z (e i)).1 j).det = 0} = 0 := by
    calc
      _ = ((noiseLaw d m).map (fun z i => (z i).1))
          {v | (Matrix.of fun i j : Fin d => v (e i) j).det = 0} := by
        symm
        apply Measure.map_apply
        · fun_prop
        · exact (isClosed_eq (Continuous.matrix_det (by fun_prop)) continuous_const).measurableSet
      _ = _ := by rw [noiseLaw_fst]
      _ = 0 := hnullCloud
  apply ae_iff.mpr
  apply measure_mono_null (fun z hz => ?_) hnull
  change ¬ Submodule.span ℝ (Set.range (fun i => (z i).1)) = ⊤ at hz
  change (Matrix.of fun i j : Fin d => (z (e i)).1 j).det = 0
  by_contra hdet
  apply hz
  have hli : LinearIndependent ℝ (fun i : Fin d => (z (e i)).1) := by
    exact Matrix.linearIndependent_row_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have htop : Submodule.span ℝ (Set.range (fun i : Fin d => (z (e i)).1)) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank
    simp
  apply top_unique
  rw [← htop]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨e i, rfl⟩

theorem hybridProb_all {d m : ℕ} (hd : 0 < d) (hm : d ≤ m) :
    hybridProb d m m = actualProb d m := by
  have h : {z : Fin m → RowNoise d | commonLevel (hybridRows z m)} =ᵐ[noiseLaw d m]
      {z | HasEllipsoidFit (fun i => (z i).1)} := by
    filter_upwards [ae_noise_spans hd hm] with z hz
    have e : hybridRows z m = fun i => rankOneRow (z i).1 := by
      funext i
      exact ite_eq_left i.isLt
    rw [e]
    exact
      rankOne_commonLevel_iff_fit hd hm (fun i => (z i).1) hz
  unfold hybridProb commonProb actualProb
  rw [measure_congr h, fitProb_eq_std hd m]
  change _ = ((Measure.pi fun _ : Fin m => standardPointLaw d) {v | HasEllipsoidFit v}).toReal
  rw [← noiseLaw_fst d m, Measure.map_apply (by fun_prop) (measurableSet_hasEllipsoidFit d m)]
  rfl

end EllipsoidFitting.CriticalCLT
