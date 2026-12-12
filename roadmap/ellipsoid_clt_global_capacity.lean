import roadmap.ellipsoid_clt_cavity_concentration
import roadmap.ellipsoid_clt_radial

/-!
# Angular capacity of the whole sample

Dividing each affine row by its primary squared radius gives equal-trace shape
matrices. The right-hand side, divided by its mean, lies on a ray through the
all-ones output. The feasible radii form a closed interval whenever the mean
measurement is positive on nonzero PSD matrices.
-/

noncomputable section

open Matrix Set
open scoped BigOperators

namespace EllipsoidFitting.CriticalCLT

private theorem eval_smul_right {d : ℕ} (A X : Mat d) (s : ℝ) :
    frobInner A (s • X) = s * frobInner A X := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

private theorem eval_continuous {d : ℕ} (A : Mat d) :
    Continuous (fun X : Mat d => frobInner A X) := by
  simp only [frobInner_eq_sum]
  fun_prop

private theorem compact_trace_one (d : ℕ) :
    IsCompact {X : Mat d | X.PosSemidef ∧ X.trace = 1} := by
  let K : Set (Mat d) := pi univ fun _ => pi univ fun _ => Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  apply hK.of_isClosed_subset (isClosed_setOfPred_posSemidef.inter
    (isClosed_eq (by fun_prop) continuous_const))
  intro X ⟨hX, ht⟩ i _ j _
  change X.trace = 1 at ht
  have hdiag (a : Fin d) : X a a ≤ X.trace :=
    Finset.single_le_sum (f := fun l => X l l) (fun _ _ => hX.diag_nonneg) (Finset.mem_univ a)
  let ei : Fin d → ℝ := Pi.single i 1
  let ej : Fin d → ℝ := Pi.single j 1
  have eji : X j i = X i j := by simpa using congrFun (congrFun hX.isHermitian.eq i) j
  have hp := hX.dotProduct_mulVec_nonneg (ei + ej)
  have hn := hX.dotProduct_mulVec_nonneg (ei - ej)
  simp [ei, ej, Pi.single_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_add, sub_mul, add_mul, mul_sub, eji] at hp hn
  constructor <;> linarith [hdiag i, hdiag j]

/-- Mean shape measurement of a witness. -/
def shapeMean {d m : ℕ} (A : Fin m → Mat d) (X : Mat d) : ℝ :=
  (∑ i, frobInner (A i) X) / m

private theorem shapeMean_smul {d m : ℕ} (A : Fin m → Mat d) (s : ℝ) (X : Mat d) :
    shapeMean A (s • X) = s * shapeMean A X := by
  simp only [shapeMean, eval_smul_right, ← Finset.mul_sum]
  ring

private theorem shapeMean_ray {d m : ℕ} (hm : 0 < m) {A : Fin m → Mat d}
    {X : Mat d} {θ : Fin m → ℝ} (hsum : ∑ i, θ i = 0)
    {b r : ℝ} (h : ∀ i, frobInner (A i) X = b * (1 + r * θ i)) :
    shapeMean A X = b := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [shapeMean, h, ← Finset.mul_sum, Finset.sum_add_distrib, hsum, hm']

/-- Output vectors measured at mean one by a PSD witness. -/
def shapeOutputs {d m : ℕ} (A : Fin m → Mat d) : Set (Fin m → ℝ) :=
  {v | ∃ X : Mat d, X.PosSemidef ∧ shapeMean A X = 1 ∧ ∀ i, frobInner (A i) X = v i}

/-- Normalization by the strictly positive mean maps the compact trace-one PSD
slice onto the whole feasible output section. -/
theorem isCompact_shapeOutputs {d m : ℕ} (A : Fin m → Mat d)
    (hpos : ∀ X : Mat d, X.PosSemidef → X ≠ 0 → 0 < shapeMean A X) :
    IsCompact (shapeOutputs A) := by
  let S := {X : Mat d | X.PosSemidef ∧ X.trace = 1}
  let f (X : Mat d) (i : Fin m) := frobInner (A i) X / shapeMean A X
  have hmean : Continuous (shapeMean A) := by
    unfold shapeMean
    exact (continuous_finsetSum _ (fun i _ => eval_continuous (A i))).div_const _
  have hn {X : Mat d} (hX : X ∈ S) : 0 < shapeMean A X := by
    apply hpos X hX.1
    rintro rfl
    simpa using hX.2
  have hcont : ContinuousOn f S :=
    continuousOn_pi.mpr fun i => (eval_continuous (A i)).continuousOn.div hmean.continuousOn
      (fun _ hx => (hn hx).ne')
  have he : shapeOutputs A = f '' S := by
    ext v
    constructor
    · rintro ⟨X, hX, hm, hv⟩
      have hne : X ≠ 0 := by rintro rfl; simp [shapeMean, frobInner] at hm
      have ht := lt_of_le_of_ne hX.trace_nonneg (Ne.symm (mt hX.trace_eq_zero_iff.mp hne))
      refine ⟨X.trace⁻¹ • X, ⟨hX.smul (inv_nonneg.mpr ht.le), ?_⟩, ?_⟩
      · simp [Matrix.trace_smul, ht.ne']
      · funext i
        simp [f, shapeMean_smul, hm, eval_smul_right, hv]
        field_simp
    · rintro ⟨X, hX, rfl⟩
      exact ⟨(shapeMean A X)⁻¹ • X, hX.1.smul (inv_nonneg.mpr (hn hX).le),
        by simp [shapeMean_smul, (hn hX).ne'],
        fun i => by simp [f, eval_smul_right, div_eq_inv_mul]⟩
  rw [he]
  exact (compact_trace_one d).image_of_continuousOn hcont

/-- Nonnegative distances attainable along a specified centered output direction. -/
def angularRayReach {d m : ℕ} (A : Fin m → Mat d) (θ : Fin m → ℝ) : Set ℝ :=
  {r | 0 ≤ r ∧ (fun i => 1 + r * θ i) ∈ shapeOutputs A}

/-- Maximum distance along the output ray, in Euclidean units for unit directions. -/
def angularRayCapacity {d m : ℕ} (A : Fin m → Mat d) (θ : Fin m → ℝ) : ℝ :=
  sSup (angularRayReach A θ)

/-- The feasible interval includes its endpoint. The equal-output witness is
the scaled identity for both normalized row ensembles. -/
theorem angularRayReach_eq_Icc {d m : ℕ} (A : Fin m → Mat d) (θ : Fin m → ℝ)
    (hpos : ∀ X : Mat d, X.PosSemidef → X ≠ 0 → 0 < shapeMean A X)
    (hθ : ∃ i, θ i ≠ 0) (hbase : (fun _ => (1 : ℝ)) ∈ shapeOutputs A) :
    angularRayReach A θ = Icc 0 (angularRayCapacity A θ) := by
  obtain ⟨j, hj⟩ := hθ
  have hK := isCompact_shapeOutputs A hpos
  have hclosed : IsClosed (angularRayReach A θ) :=
    isClosed_Ici.inter (hK.isClosed.preimage (by fun_prop : Continuous (fun r : ℝ => fun i => 1+r*θ i)))
  have hcomp : IsCompact (angularRayReach A θ) := by
    apply (hK.image (f := fun v => (v j - 1) / θ j) (by fun_prop)).of_isClosed_subset hclosed
    intro r hr
    exact ⟨_, hr.2, by field_simp [hj]; ring⟩
  have hzero : 0 ∈ angularRayReach A θ := ⟨le_rfl, by simpa using hbase⟩
  have htop := hcomp.sSup_mem ⟨0,hzero⟩
  let c := angularRayCapacity A θ
  change c ∈ angularRayReach A θ at htop
  ext r
  constructor
  · intro hr
    exact ⟨hr.1, le_csSup hcomp.bddAbove hr⟩
  · rintro ⟨hr, hrc⟩
    change r ≤ c at hrc
    by_cases hc : c = 0
    · have : r = 0 := le_antisymm (hc ▸ hrc) hr
      simpa [this] using hzero
    have hcpos : 0 < c := lt_of_le_of_ne htop.1 (Ne.symm hc)
    obtain ⟨X, hX, hmX, hx⟩ := hbase
    obtain ⟨Y, hY, hmY, hy⟩ := htop.2
    let t := r / c
    have ht : 0 ≤ t := div_nonneg hr hcpos.le
    have ht' : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_one hcpos).mpr hrc)
    let Z := (1-t) • X + t • Y
    have hz (i : Fin m) : frobInner (A i) Z = 1 + r * θ i := by
      rw [show Z = _ from rfl, frobInner_add_right, eval_smul_right, eval_smul_right, hx, hy]
      dsimp [t]
      field_simp
      ring
    refine ⟨hr, Z, (hX.smul ht').add (hY.smul ht), ?_, hz⟩
    change ((∑ i, frobInner (A i) Z) / m) = 1
    dsimp only [Z]
    simp_rw [frobInner_add_right, eval_smul_right]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_div, mul_div_assoc,
      mul_div_assoc, ← shapeMean, ← shapeMean, hmX, hmY]
    ring


/-- A spectral floor for the mean shape matrix gives positive mean measurement
for every nonzero PSD witness. -/
theorem shapeMean_pos_of_floor {d m : ℕ} {A : Fin m → Mat d} {ε : ℝ} (he : 0 < ε)
    (hfloor : (((m : ℝ)⁻¹ • ∑ i, A i) - ε • (1 : Mat d)).PosSemidef)
    (X : Mat d) (hX : X.PosSemidef) (hne : X ≠ 0) : 0 < shapeMean A X := by
  have ht := lt_of_le_of_ne hX.trace_nonneg (Ne.symm (mt hX.trace_eq_zero_iff.mp hne))
  have hp := frobInner_nonneg_of_posSemidef hX hfloor
  have hsum : frobInner X (∑ i, A i) = ∑ i, frobInner (A i) X := by
    simp_rw [frobInner_comm (A _) X]
    simp [frobInner, Matrix.mul_sum, Matrix.trace_sum]
  rw [frobInner_sub_right, eval_smul_right, eval_smul_right, frobInner_one_right, hsum] at hp
  rw [shapeMean, div_eq_inv_mul]
  linarith [mul_pos he ht]

/-- Equal shape traces give the same base point for the two angular SDPs. -/
theorem ones_mem_shapeOutputs {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (A : Fin m → Mat d) (htr : ∀ i, (A i).trace = d) :
    (fun _ => (1 : ℝ)) ∈ shapeOutputs A := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let X := (d : ℝ)⁻¹ • (1 : Mat d)
  have hv i : frobInner (A i) X = 1 := by simp [X, eval_smul_right, frobInner_one_right, htr, hd']
  exact ⟨X, Matrix.PosSemidef.one.smul (by positivity : 0 ≤ (d : ℝ)⁻¹),
    by simp [shapeMean, hv, show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne'], hv⟩

/-- Positive row weights, written as a mean times a centered ray, recover the
original common-level event for the centered matrices. -/
theorem commonLevel_iff_angularRayCapacity {d m : ℕ} (hm : 0 < m)
    (B A : Fin m → Mat d) (w θ : Fin m → ℝ) {s r : ℝ}
    (hs : 0 < s) (hr : 0 ≤ r) (hw : ∀ i, 0 < w i)
    (hrow : ∀ i, A i = w i • affineMeasurement (B i))
    (hdir : ∀ i, w i = s * (1 + r * θ i)) (hsum : ∑ i, θ i = 0)
    (hθ : ∃ i, θ i ≠ 0) (hbase : (fun _ => (1 : ℝ)) ∈ shapeOutputs A)
    (hpos : ∀ X : Mat d, X.PosSemidef → X ≠ 0 → 0 < shapeMean A X) :
    commonLevel B ↔ r ≤ angularRayCapacity A θ := by
  have ha (i : Fin m) (X : Mat d) : frobInner (A i) X =
      w i * (X.trace + Real.sqrt 2 * frobInner (B i) X) := by
    rw [hrow, frobInner_smul_left, affineMeasurement, frobInner_add_left, frobInner_one_left,
      frobInner_smul_left]
  have he := angularRayReach_eq_Icc A θ hpos hθ hbase
  constructor
  · rintro ⟨X,hX,hne,b,hb⟩
    let t := s * (X.trace + Real.sqrt 2 * b)
    have hx (i : Fin m) : frobInner (A i) X = t * (1+r*θ i) := by
      rw [ha, hb, hdir]
      dsimp [t]
      ring
    have hmean := shapeMean_ray hm hsum hx
    have ht : 0 < t := hmean ▸ hpos X hX hne
    have hin : r ∈ angularRayReach A θ := by
      refine ⟨hr, t⁻¹ • X, hX.smul (inv_nonneg.mpr ht.le), ?_, fun i => ?_⟩
      · simp [shapeMean_smul, hmean, ht.ne']
      · rw [eval_smul_right, hx, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    exact (he ▸ hin : r ∈ Icc 0 (angularRayCapacity A θ)).2
  · intro hc
    have hin : r ∈ angularRayReach A θ := he.symm ▸ (show r ∈ Icc _ _ from ⟨hr,hc⟩)
    obtain ⟨X, hX, hmean, hx⟩ := hin.2
    have hne : X ≠ 0 := by rintro rfl; simp [shapeMean, frobInner] at hmean
    refine ⟨X, hX, hne, (s⁻¹-X.trace)/Real.sqrt 2, fun i => ?_⟩
    have ht : frobInner (A i) X = 1 + r * θ i := hx i
    rw [ha] at ht
    have hi : 1+r*θ i = w i / s := by rw [hdir]; field_simp
    rw [hi, div_eq_mul_inv] at ht
    have hi' := mul_left_cancel₀ (hw i).ne' ht
    apply (eq_div_iff (by positivity : Real.sqrt 2 ≠ 0)).mpr
    linarith


/-- Inverse primary radii after removing their sample mean. -/
def relativeWeights {m : ℕ} (w : Fin m → ℝ) (i : Fin m) : ℝ :=
  w i / ((∑ j, w j) / m) - 1

/-- Euclidean length of the centered relative inverse radii. -/
def weightDistance {m : ℕ} (w : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i, relativeWeights w i ^ 2)

/-- Unit direction of the relative weights on samples with unequal radii. -/
def weightDirection {m : ℕ} (w : Fin m → ℝ) (i : Fin m) : ℝ :=
  relativeWeights w i / weightDistance w

/-- Removing the primary radius from the affine measurement gives either the
spherical outer product or a scalar identity plus traceless Gaussian noise. -/
theorem angularShape_formulas {d : ℕ} (hd : 0 < d) (z : RowNoise d)
    (hR : 0 < radiusSq z.1) :
    ((d : ℝ) / radiusSq z.1) • affineMeasurement (rankOneRow z.1) =
      ((d : ℝ) / radiusSq z.1) • vecMulVec z.1 z.1 ∧
    ((d : ℝ) / radiusSq z.1) • affineMeasurement (oneLegRow z) =
      1 + Real.sqrt (2 * radiusSq z.2.1 / radiusSq z.1) • tracelessGaussian z.2.2 := by
  refine ⟨by rw [affine_rankOneRow_matrix], ?_⟩
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hR' : 0 ≤ radiusSq z.2.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [affine_oneLegRow_matrix hd, smul_add, smul_smul, smul_smul,
    show (d : ℝ) / radiusSq z.1 * (radiusSq z.1 / d) = 1 by field_simp, one_smul]
  congr 1
  rw [oneLegScale, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_mul hR.le]
  field_simp
  apply congrArg (fun a : ℝ => a • tracelessGaussian z.2.2)
  field_simp
  linear_combination Real.sqrt (radiusSq z.2.1) * Real.sq_sqrt hR.le

/-- The centered rows used by either endpoint yield normalized shape matrices
of trace exactly d. -/
theorem angularShape_trace {d : ℕ} (hd : 0 < d) (z : RowNoise d) (hR : 0 < radiusSq z.1)
    (B : Mat d) (hB : B = rankOneRow z.1 ∨ B = oneLegRow z) :
    (((d : ℝ) / radiusSq z.1) • affineMeasurement B).trace = d := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨hT,hJ⟩ := angularShape_formulas hd z hR
  rcases hB with rfl | rfl
  · rw [hT, Matrix.trace_smul]
    have h : (vecMulVec z.1 z.1).trace = radiusSq z.1 := by
      simp [Matrix.trace, Matrix.vecMulVec_apply, radiusSq, sq]
    simp [h, hR.ne']
  · have hz : (tracelessGaussian z.2.2).trace = 0 := by
      simp [tracelessGaussian, Matrix.trace_sub, Matrix.trace_smul, hd']
    simp [hJ, Matrix.trace_add, Matrix.trace_smul, hz]

/-- Deterministic endpoint identity on a sample with positive, unequal radii
and positive mean shape on the nonzero PSD cone. It applies to either pure
ensemble and also to mixtures. -/
theorem rowSample_iff_angularRayCapacity {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (z : Fin m → RowNoise d) (B : Fin m → Mat d)
    (hB : ∀ i, B i = rankOneRow (z i).1 ∨ B i = oneLegRow (z i))
    (hR : ∀ i, 0 < radiusSq (z i).1) :
    let w := fun i => (d : ℝ) / radiusSq (z i).1
    let A := fun i => w i • affineMeasurement (B i)
    0 < weightDistance w →
    (∀ X : Mat d, X.PosSemidef → X ≠ 0 → 0 < shapeMean A X) →
    (commonLevel B ↔ weightDistance w ≤ angularRayCapacity A (weightDirection w)) := by
  intro w A hr hpos
  let s := (∑ i, w i) / m
  let r := weightDistance w
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hw (i : Fin m) : 0 < w i := div_pos hd' (hR i)
  have hs : 0 < s := div_pos (Finset.sum_pos (fun i _ => hw i) (Finset.univ_nonempty_iff.mpr
    ⟨⟨0,hm⟩⟩)) hm'
  have hdef i : relativeWeights w i = w i / s - 1 := rfl
  have hsum : ∑ i, relativeWeights w i = 0 := by
    simp_rw [hdef]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    have hws : ∑ i, w i = s*m := (div_mul_cancel₀ _ hm'.ne').symm
    rw [hws]
    simp [hs.ne']
  have hθ : ∃ i, weightDirection w i ≠ 0 := by
    by_contra! hf
    have hz i : relativeWeights w i = 0 := (div_eq_zero_iff.mp (hf i)).resolve_right hr.ne'
    simp [weightDistance, hz] at hr
  apply commonLevel_iff_angularRayCapacity hm B A w (weightDirection w) hs hr.le hw
    (fun _ => rfl) _ _ hθ
    (ones_mem_shapeOutputs hd hm A (fun i => angularShape_trace hd (z i) (hR i) (B i) (hB i))) hpos
  · intro i
    dsimp only [weightDirection]
    rw [hdef]
    field_simp [hr.ne',hs.ne']
    ring
  · simp [weightDirection, ← Finset.sum_div, hsum]

/-- A whole-sample ray crossing for positive radii. When the radii coincide the common
shape witness gives a common centered level and the distance is zero. -/
theorem rowSample_iff_angularRayCapacity_all_radii {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (z : Fin m → RowNoise d) (B : Fin m → Mat d)
    (hB : ∀ i, B i = rankOneRow (z i).1 ∨ B i = oneLegRow (z i))
    (hR : ∀ i, 0 < radiusSq (z i).1) :
    let w := fun i => (d : ℝ) / radiusSq (z i).1
    let A := fun i => w i • affineMeasurement (B i)
    (∀ X : Mat d, X.PosSemidef → X ≠ 0 → 0 < shapeMean A X) →
    (commonLevel B ↔ weightDistance w ≤ angularRayCapacity A (weightDirection w)) := by
  intro w A hpos
  by_cases hr : 0 < weightDistance w
  · exact rowSample_iff_angularRayCapacity hd hm z B hB hR hr hpos
  have hzero : weightDistance w = 0 := le_antisymm (le_of_not_gt hr) (Real.sqrt_nonneg _)
  have hzsum : ∑ i, relativeWeights w i ^ 2 = 0 :=
    (Real.sqrt_eq_zero (Finset.sum_nonneg (fun i _ => sq_nonneg _))).mp hzero
  let s := (∑ i, w i) / m
  let j : Fin m := ⟨0, hm⟩
  have hs : 0 < s := div_pos (Finset.sum_pos
    (fun i _ => div_pos (by exact_mod_cast hd : 0 < (d : ℝ)) (hR i))
    ⟨j, Finset.mem_univ _⟩) (by exact_mod_cast hm)
  have hconst (i : Fin m) : w i = s := by
    apply (div_eq_one_iff_eq hs.ne').mp
    have he := Finset.single_le_sum (f := fun k => relativeWeights w k ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hzsum] at he
    have hz : relativeWeights w i = 0 := by nlinarith [sq_nonneg (relativeWeights w i)]
    exact sub_eq_zero.mp hz
  have hbase := ones_mem_shapeOutputs hd hm A
    (fun i => angularShape_trace hd (z i) (hR i) (B i) (hB i))
  obtain ⟨X, hX, hmX, hv⟩ := hbase
  have hne : X ≠ 0 := by rintro rfl; simp [shapeMean, frobInner] at hmX
  have hf : commonLevel B := by
    refine ⟨X, hX, hne, (1/s-X.trace)/Real.sqrt 2, fun i => ?_⟩
    have he : frobInner (w i • affineMeasurement (B i)) X = 1 := hv i
    rw [frobInner_smul_left, hconst, affineMeasurement, frobInner_add_left, frobInner_one_left,
      frobInner_smul_left] at he
    have ht : X.trace + Real.sqrt 2 * frobInner (B i) X = 1/s :=
      (eq_div_iff hs.ne').mpr ((mul_comm _ s).trans he)
    apply (eq_div_iff (by positivity : Real.sqrt 2 ≠ 0)).mpr
    linarith
  exact iff_of_true hf (hzero ▸ Real.sSup_nonneg fun _ h => h.1)

private theorem rankOne_shapeMean_pos {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (g : Fin m → Fin d → ℝ) (hspan : Submodule.span ℝ (Set.range g) = ⊤)
    (hR : ∀ i, 0 < radiusSq (g i)) (X : Mat d) (hX : X.PosSemidef) (hne : X ≠ 0) :
    0 < shapeMean (fun i => ((d : ℝ) / radiusSq (g i)) • affineMeasurement (rankOneRow (g i))) X := by
  let q (i : Fin m) := g i ⬝ᵥ (X *ᵥ g i)
  have hq i : 0 ≤ q i := by simpa [q] using hX.dotProduct_mulVec_nonneg (g i)
  have hex : ∃ i, 0 < q i := by
    by_contra! hz
    have hker : Submodule.span ℝ (Set.range g) ≤ LinearMap.ker X.mulVecLin := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply hX.dotProduct_mulVec_zero_iff.mp
      simpa [q] using le_antisymm (hz i) (hq i)
    rw [hspan] at hker
    apply hne
    apply Matrix.mulVec_injective
    funext y
    have hy : X *ᵥ y = 0 := hker (Submodule.mem_top (R := ℝ) (x := y))
    simpa using hy
  obtain ⟨i, hi⟩ := hex
  have hw j : 0 < (d : ℝ) / radiusSq (g j) := div_pos (by exact_mod_cast hd) (hR j)
  have he j : frobInner (((d : ℝ) / radiusSq (g j)) • affineMeasurement (rankOneRow (g j))) X =
      ((d : ℝ) / radiusSq (g j)) * q j := by
    rw [frobInner_smul_left, affineMeasurement, frobInner_add_left, frobInner_one_left,
      frobInner_smul_left, rankOne_evaluation, ← mul_assoc, mul_inv_cancel₀ (by positivity),
      one_mul, add_sub_cancel]
  unfold shapeMean
  simp_rw [he]
  exact div_pos ((mul_pos (hw i) hi).trans_le (Finset.single_le_sum
    (fun j _ => mul_nonneg (hw j).le (hq j)) (Finset.mem_univ i))) (by exact_mod_cast hm)

/-- Crossing probability of the angular capacity for the rank-one ensemble. -/
def rankOneAngularRayProb (d m : ℕ) : ℝ :=
  ((noiseLaw d m) {z |
      let w := fun i => (d : ℝ) / radiusSq (z i).1
      let A := fun i => w i • affineMeasurement (rankOneRow (z i).1)
      weightDistance w ≤ angularRayCapacity A (weightDirection w)}).toReal

open MeasureTheory in
/-- Exact true fitting probability as a crossing of the angular capacity of the entire
sample. Spanning makes the mean positive; equal positive radii fit at radius zero. -/
theorem actualProb_eq_angularRayCapacity {d m : ℕ} (hd : 0 < d) (hdm : d ≤ m) :
    actualProb d m = rankOneAngularRayProb d m := by
  classical
  let hm := hd.trans_le hdm
  have hrad : ∀ᵐ z ∂noiseLaw d m, ∀ i, 0 < radiusSq (z i).1 := by
    apply ae_all_iff.mpr
    intro i
    have hp : MeasurePreserving (fun z : Fin m → RowNoise d => (z i).1)
        (noiseLaw d m) (standardPointLaw d) :=
      measurePreserving_fst.comp (measurePreserving_eval _ i)
    exact hp.quasiMeasurePreserving.ae (p := fun g : Fin d → ℝ => 0 < radiusSq g)
      (ae_standardPoint_radius_pos hd)
  rw [← hybridProb_all hd hdm]
  unfold hybridProb commonProb rankOneAngularRayProb
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [ae_noise_spans hd hdm, hrad] with z hspan hR
  let g := fun i : Fin m => (z i).1
  let w := fun i : Fin m => (d : ℝ) / radiusSq (g i)
  let A := fun i => w i • affineMeasurement (rankOneRow (g i))
  have hall : hybridRows z m = fun i => rankOneRow (g i) := by
    funext i
    exact ite_eq_left i.isLt
  change commonLevel (hybridRows z m) ↔ weightDistance w ≤ angularRayCapacity A (weightDirection w)
  rw [hall]
  exact rowSample_iff_angularRayCapacity_all_radii hd hm z _ (fun _ => Or.inl rfl) hR
    (rankOne_shapeMean_pos hd hm g hspan hR)

end EllipsoidFitting.CriticalCLT
