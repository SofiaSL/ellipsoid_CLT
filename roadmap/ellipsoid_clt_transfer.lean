import roadmap.ellipsoid_clt_resampling
import roadmap.ellipsoid_clt_radial
import roadmap.ellipsoid_clt_cavity_concentration

/-!
# Comparing true Gaussian points with the one-independent-radius surrogate

This module reduces critical-window comparison to a signed estimate for extrema of
three explicit scalar functions on the *same* random cavity spectrahedron. The functions
are obtained by solving the inserted row's equation for the inverse squared Gaussian
radius. Conditional on the directions and the other rows, this radius has a known law.
The finite-dimensional conditioning identity is proved below. Concentration of the
average cavity measurement makes the finite comparison error vanish at critical scale.
The endpoint telescope and error estimate identify the signed response up to a
vanishing remainder, with no assumption about the size of the response itself.

All differences use the order **true minus surrogate**. In a mixed cavity the intermediate
full radial row serves only to split this difference; the cavity does not have the law
of an independent full-radial experiment. Matching entry covariances does not evaluate
either term. The former zero-balance conjecture is retained only as a proposition
for testing against the lower bound in `ellipsoid_clt_sections`.
-/

noncomputable section

open MeasureTheory Matrix Filter Topology
open scoped BigOperators

namespace EllipsoidFitting.CriticalCLT

/-! ## Leaving out the inserted row -/

/-- In the `k`th replacement, indices below `k` are true, those above are one-leg.
The row at `k` is omitted. The conditional witness has been normalized to common level 1. -/
def cavityWitnesses {d m : ℕ} (z : Fin m → RowNoise d) (k : ℕ) : Set (Mat d) :=
  {X | X.PosSemidef ∧ ∀ i : Fin m, i.val ≠ k →
    frobInner (affineMeasurement (hybridRows z k i)) X = 1}

private theorem cavity_trace_le {d m : ℕ} {z : Fin m → RowNoise d} {k : ℕ}
    (hm : 2 ≤ m) (hk : k < m) (hgood : goodCavity z k)
    {X : Mat d} (hX : X ∈ cavityWitnesses z k) : X.trace ≤ 2 := by
  classical
  let i0 : Fin m := ⟨k,hk⟩
  let F (i : Fin m) := if i.val = k then (0 : Mat d) else affineMeasurement (hybridRows z k i)
  have hF (i : Fin m) : frobInner X (F i) = if i = i0 then 0 else 1 := by
    by_cases h : i = i0
    · subst i
      simp [F, i0, frobInner_comm X, frobInner_zero_left]
    · have hne : i.val ≠ k := by simpa [i0, Fin.ext_iff] using h
      simp [F, hne, h, frobInner_comm X, hX.2 i hne]
  have hsum : frobInner X (∑ i, F i) = ((m-1 : ℕ):ℝ) := by
    have e : frobInner X (∑ i, F i) = ∑ i, frobInner X (F i) := by
      simp [frobInner, Matrix.mul_sum, Matrix.trace_sum]
    rw [e]
    simp_rw [hF]
    simp [Finset.sum_ite, Finset.filter_ne', Nat.cast_sub (by omega : 1 ≤ m)]
  have h := frobInner_nonneg_of_posSemidef hX.1 hgood
  change 0 ≤ frobInner X ((((m-1:ℕ):ℝ)⁻¹ • ∑ i, F i) - (2:ℝ)⁻¹ • 1) at h
  rw [frobInner_sub_right, frobInner_comm X, frobInner_smul_left, frobInner_comm _ X, hsum,
    frobInner_comm X, frobInner_smul_left, frobInner_one_left] at h
  have hn : ((m-1:ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : m-1 ≠ 0)
  rw [inv_mul_cancel₀ hn] at h
  linarith

/-- The cavity bound makes the normalized witness set compact, even though the
unshifted Gaussian angular measurements need not be positive semidefinite. -/
theorem cavity_compact {d m : ℕ} {z : Fin m → RowNoise d} {k : ℕ}
    (_hd : 0 < d) (hm : 2 ≤ m) (hk : k < m) (hgood : goodCavity z k) :
    IsCompact (cavityWitnesses z k) ∧ Convex ℝ (cavityWitnesses z k) := by
  classical
  constructor
  · let K : Set (Mat d) := Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (-2:ℝ) 2))
    have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed (cavityWitnesses z k) := by
      have e : cavityWitnesses z k = {X : Mat d | X.PosSemidef} ∩
        ⋂ i : Fin m, ⋂ (_ : i.val ≠ k), {X | frobInner (affineMeasurement (hybridRows z k i)) X = 1} := by
        ext X; simp [cavityWitnesses]
      rw [e]
      apply isClosed_setOfPred_posSemidef.inter
      apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro hi
      exact isClosed_eq (f := fun X : Mat d => frobInner (affineMeasurement (hybridRows z k i)) X)
        (by simp only [frobInner_eq_sum]; fun_prop) continuous_const
    apply hK.of_isClosed_subset hclosed
    intro X hX i _ j _
    have htr := cavity_trace_le hm hk hgood hX
    have hdiag (a : Fin d) : X a a ≤ X.trace :=
      Finset.single_le_sum (f := fun l => X l l) (fun _ _ => hX.1.diag_nonneg) (Finset.mem_univ a)
    let ei : Fin d → ℝ := Pi.single i 1
    let ej : Fin d → ℝ := Pi.single j 1
    have eij : X j i = X i j := by simpa using congrFun (congrFun hX.1.isHermitian.eq i) j
    have hp := hX.1.dotProduct_mulVec_nonneg (ei + ej)
    have hn := hX.1.dotProduct_mulVec_nonneg (ei - ej)
    simp [ei, ej, Pi.single_apply, Matrix.mulVec, dotProduct,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, add_mul, sub_mul, eij] at hp hn
    constructor <;> linarith [hdiag i, hdiag j]
  · intro X hX Y hY a b ha hb hab
    refine ⟨(hX.1.smul ha).add (hY.1.smul hb), fun i hi => ?_⟩
    rw [frobInner_add_right, frobInner_comm _ (a • X), frobInner_smul_left, frobInner_comm X,
      hX.2 i hi, frobInner_comm _ (b • Y), frobInner_smul_left, frobInner_comm Y, hY.2 i hi]
    simpa using hab

/-- The CDF of the reciprocal of an independent squared standard Gaussian length.
We use it only for positive `d`, when the distribution has no atoms. -/
def invRadiusCDF (d : ℕ) (t : ℝ) : ℝ :=
  ((standardPointLaw d) {g | (radiusSq g)⁻¹ ≤ t}).toReal

/-- Integrating over the inserted radius turns a nonempty compact interval into a
CDF increment. The empty feasible cavity contributes zero. -/
def intervalMass {d : ℕ} (C : Set (Mat d)) (f : Mat d → ℝ) : ℝ := by
  classical
  exact if C.Nonempty then invRadiusCDF d (sSup (f '' C)) - invRadiusCDF d (sInf (f '' C))
    else 0

/-- A true row accepts a single witness precisely at inverse radius `uᵀ X u`. -/
def trueInverseLevel {d : ℕ} (z : RowNoise d) (X : Mat d) : ℝ :=
  (radiusSq z.1)⁻¹ * (z.1 ⬝ᵥ (X *ᵥ z.1))

/-- For a full radial row the inserted affine equation is linear in the squared radius. -/
def fullInverseLevel {d : ℕ} (z : RowNoise d) (X : Mat d) : ℝ :=
  X.trace / d + Real.sqrt 2 / Real.sqrt ((d : ℝ) * (d + 2)) *
    frobInner (tracelessGaussian z.2.2) X

/-- For one independent radius set `y=1/R`. The equation is
`y = trace(X)/d + b sqrt(y)` with `b=sqrt(2R') ⟨H⁰,X⟩/d`.
A nonzero PSD witness has strictly positive trace, giving a unique positive root. -/
def oneLegInverseLevel {d : ℕ} (z : RowNoise d) (X : Mat d) : ℝ :=
  let b := Real.sqrt (2 * radiusSq z.2.1) / d * frobInner (tracelessGaussian z.2.2) X
  ((b + Real.sqrt (b^2 + 4 * (X.trace / d))) / 2)^2

/-- Elementary scalar root used when conditioning the one-leg extension on the ghost
radius and on the angular matrix. -/
theorem oneLeg_positive_root {y c b : ℝ} (hy : 0 < y) (hc : 0 < c) :
    y = c + b * Real.sqrt y ↔ y = ((b + Real.sqrt (b^2 + 4*c))/2)^2 := by
  have hs := Real.sq_sqrt hy.le
  have hquad : 0 ≤ b^2 + 4*c := by positivity
  have ht := Real.sq_sqrt hquad
  have hpos : 0 < b + Real.sqrt (b^2 + 4*c) := by
    have habs : |b| < Real.sqrt (b^2 + 4*c) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    linarith [neg_abs_le b]
  constructor
  · intro he
    have hsg : 0 < 2*Real.sqrt y - b := by
      by_contra! h
      have aux := mul_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg y)
      nlinarith
    have hsqr : (2*Real.sqrt y-b)^2 = (Real.sqrt (b^2+4*c))^2 := by nlinarith
    have heq : 2*Real.sqrt y-b = Real.sqrt (b^2+4*c) := by
      exact (sq_eq_sq₀ hsg.le (Real.sqrt_nonneg _)).mp hsqr
    rw [show (b+Real.sqrt (b^2+4*c))/2 = Real.sqrt y by linarith, hs]
  · intro he
    have root : Real.sqrt y = (b+Real.sqrt (b^2+4*c))/2 := by
      rw [he, Real.sqrt_sq (by positivity)]
    rw [root]
    nlinarith

/-- Probability of a mixed step with a given inserted row construction. -/
def insertedProb {d : ℕ} (F : RowNoise d → Mat d) (m k : ℕ) : ℝ := by
  classical
  exact commonProb (d := d) (m := m) fun z i =>
    if i.val = k then F (z i) else hybridRows z k i

/-- The same extension with the cavity required to have a bounded trace slice. -/
def goodInsertedProb {d : ℕ} (F : RowNoise d → Mat d) (m k : ℕ) : ℝ := by
  classical
  exact ((noiseLaw d m) {z | goodCavity z k ∧ commonLevel
    (fun i => if i.val = k then F (z i) else hybridRows z k i)}).toReal

/-- Integrated cavity interval mass; the insertion's direction and its radius are
independent, and the full and one-leg inverse levels use only the ghost and angular
coordinates of the insertion. -/
def insertionFlux {d : ℕ} (f : RowNoise d → Mat d → ℝ) (m k : ℕ) : ℝ := by
  classical
  exact ∫ z, (if h : k < m then
    if goodCavity z k then intervalMass (cavityWitnesses z k) (f (z ⟨k,h⟩)) else 0
    else 0) ∂noiseLaw d m

private theorem true_insertedProb (d m k : ℕ) :
    insertedProb (fun z : RowNoise d => rankOneRow z.1) m k = hybridProb d m (k+1) := by
  apply congrArg (commonProb (d := d) (m := m))
  funext z i
  by_cases h : i.val = k
  · simp [h, hybridRows]
  · have h' : i.val < k + 1 ↔ i.val < k := by omega
    simp [h, hybridRows, h']

private theorem oneLeg_insertedProb (d m k : ℕ) :
    insertedProb (oneLegRow (d := d)) m k = hybridProb d m k := by
  apply congrArg (commonProb (d := d) (m := m))
  funext z i
  by_cases h : i.val = k <;> simp [h, hybridRows]

/-! ## Conditioning on the inserted radius -/

section Conditioning

open ProbabilityTheory EllipsoidFitting.Graph.RemainingScaffold

/-- The exceptional event is measurable even though the cavity witnesses are quantified
over a continuous cone: the test here involves just one matrix eigenvalue inequality. -/
theorem measurableSet_goodCavity (d m k : ℕ) :
    MeasurableSet {z : Fin m → RowNoise d | goodCavity z k} := by
  classical
  let F : (Fin m → RowNoise d) → Mat d := fun z =>
    (((m - 1 : ℕ) : ℝ)⁻¹ •
      (∑ i : Fin m, if i.val = k then (0 : Mat d) else affineMeasurement (hybridRows z k i))
    - (2 : ℝ)⁻¹ • (1 : Mat d))
  change MeasurableSet (F ⁻¹' {C : Mat d | C.PosSemidef})
  apply (isClosed_setOfPred_posSemidef.preimage _).measurableSet
  have hterm (i : Fin m) : Continuous fun z : Fin m → RowNoise d =>
      if i.val = k then (0 : Mat d) else affineMeasurement (hybridRows z k i) := by
    unfold hybridRows
    split_ifs <;> fun_prop [affineMeasurement, rankOneRow, oneLegRow, traceAxis, oneLegScale,
      traceCoordinate, tracelessGaussian, canonicalGaussian, radiusSq, Matrix.vecMulVec]
  dsimp only [F]
  fun_prop

private theorem ae_invRadius_ne {d : ℕ} (hd : 0 < d) (c : ℝ) :
    ∀ᵐ g ∂standardPointLaw d, (radiusSq g)⁻¹ ≠ c := by
  let ν := gaussianReal 0 (1 : NNReal)
  let _ : NullSingletonClass ν := nullSingletonClass_gaussianReal (by norm_num)
  let P : MvPolynomial (Fin d) ℝ := (∑ i, MvPolynomial.X i ^ 2) - MvPolynomial.C c⁻¹
  have he (g : Fin d → ℝ) : MvPolynomial.eval g P = radiusSq g - c⁻¹ := by
    simp [P, radiusSq, map_sum]
  have hn : P ≠ 0 := by
    intro hz
    have h0 := he (fun _ => 0)
    have h1 := he (fun _ => 1)
    simp [hz, radiusSq] at h0 h1
    have hr : (0 : ℝ) < d := by exact_mod_cast hd
    rw [h0, _root_.inv_zero, sub_zero] at h1
    linarith
  have h := MvPolynomial.measure_pi_zeroSet_eq_zero ν P hn
  rw [ae_iff]
  have hs : {g : Fin d → ℝ | ¬ (radiusSq g)⁻¹ ≠ c} =
      {g | MvPolynomial.eval g P = 0} := by
    ext g
    simp [he, inv_eq_iff_eq_inv, sub_eq_zero]
  rw [hs]
  exact h

/-- The reciprocal radius in dimension `n` hits the compact interval of witness
measurements with probability equal to the CDF increment between its extrema. -/
theorem invRadiusCDF_compact_image {d n : ℕ} (hd : 0 < n) {C : Set (Mat d)}
    (hC : IsCompact C) (hv : Convex ℝ C) {f : Mat d → ℝ} (hf : Continuous f) :
    invRadiusCDF n (sSup (f '' C)) - invRadiusCDF n (sInf (f '' C)) =
      (standardPointLaw n).real {g | ∃ X ∈ C, f X = (radiusSq g)⁻¹} := by
  classical
  by_cases hn : C.Nonempty
  · let S := f '' C
    let a := sInf S
    let b := sSup S
    have hi : S = Set.Icc a b :=
      eq_Icc_of_connected_compact ((hv.isConnected hn).image f hf.continuousOn) (hC.image hf)
    have hab : a ≤ b := Set.nonempty_Icc.mp (hi ▸ hn.image f : (Set.Icc a b).Nonempty)
    have hm : Measurable (fun g : Fin n → ℝ => (radiusSq g)⁻¹) := by unfold radiusSq; fun_prop
    have he : {g : Fin n → ℝ | ∃ X ∈ C, f X = (radiusSq g)⁻¹} =ᵐ[standardPointLaw n]
        {g | (radiusSq g)⁻¹ ≤ b} \ {g | (radiusSq g)⁻¹ ≤ a} := by
      filter_upwards [ae_invRadius_ne hd a] with g hg
      change (radiusSq g)⁻¹ ∈ S ↔ _
      rw [hi]
      change (a ≤ (radiusSq g)⁻¹ ∧ (radiusSq g)⁻¹ ≤ b) ↔ ((radiusSq g)⁻¹ ≤ b ∧ ¬(radiusSq g)⁻¹ ≤ a)
      constructor <;> intro h <;> constructor <;> rcases h with ⟨h₁,h₂⟩ <;> order
    rw [measureReal_congr he, measureReal_sdiff (fun _ hx => le_trans hx hab)
      (measurableSet_le hm measurable_const)]
    simp [invRadiusCDF, a, b, S, measureReal_def]
  · simp [Set.not_nonempty_iff_eq_empty.mp hn]


private theorem intervalMass_eq_hit {d : ℕ} (hd : 0 < d) {C : Set (Mat d)}
    (hC : IsCompact C) (hv : Convex ℝ C) {f : Mat d → ℝ} (hf : Continuous f) :
    intervalMass C f = (standardPointLaw d).real {g | ∃ X ∈ C, f X = (radiusSq g)⁻¹} := by
  classical
  by_cases hn : C.Nonempty
  · simpa only [intervalMass, ite_eq_left hn] using invRadiusCDF_compact_image hd hC hv hf
  · simp [Set.not_nonempty_iff_eq_empty.mp hn, intervalMass]

/-- On the good cavity event, a nonzero common-level witness normalizes to
affine level one for both the background and the inserted measurement. -/
theorem commonLevel_iff_affine_insertion {d m : ℕ} {z : Fin m → RowNoise d}
    (hm : 2 ≤ m) (j : Fin m) (A : Mat d) (hg : goodCavity z j.val) :
    commonLevel (fun i => if i.val = j.val then A else hybridRows z j.val i) ↔
      ∃ X ∈ cavityWitnesses z j.val, frobInner (affineMeasurement A) X = 1 := by
  classical
  let B (i : Fin m) := if i.val = j.val then A else hybridRows z j.val i
  have ha (M X : Mat d) : frobInner (affineMeasurement M) X =
      X.trace + Real.sqrt 2 * frobInner M X := by
    rw [affineMeasurement, frobInner_add_left, frobInner_one_left, frobInner_smul_left]
  constructor
  · rintro ⟨X, hX, hne, b, he⟩
    let t := X.trace + Real.sqrt 2 * b
    have hB (i : Fin m) : frobInner (affineMeasurement (B i)) X = t := by
      rw [ha, show frobInner (B i) X = b from he i]
    let F (i : Fin m) := if i.val = j.val then (0 : Mat d) else affineMeasurement (hybridRows z j.val i)
    have hF (i : Fin m) : frobInner X (F i) = if i = j then 0 else t := by
      by_cases hij : i = j
      · subst i; simp [F, frobInner_comm X, frobInner_zero_left]
      · have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simpa [F, B, hij, hij', frobInner_comm X] using hB i
    have hsum : frobInner X (∑ i, F i) = ((m - 1 : ℕ) : ℝ) * t := by
      have e : frobInner X (∑ i, F i) = ∑ i, frobInner X (F i) := by
        simp [frobInner, Matrix.mul_sum, Matrix.trace_sum]
      rw [e]
      simp_rw [hF]
      simp [Finset.sum_ite, Finset.filter_ne', Nat.cast_sub (by omega : 1 ≤ m)]
    have h := frobInner_nonneg_of_posSemidef hX hg
    change 0 ≤ frobInner X ((((m - 1 : ℕ) : ℝ)⁻¹ • ∑ i, F i) - (2 : ℝ)⁻¹ • 1) at h
    rw [frobInner_sub_right, frobInner_comm X, frobInner_smul_left, frobInner_comm _ X, hsum,
      frobInner_comm X, frobInner_smul_left, frobInner_one_left] at h
    have hn : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - 1 ≠ 0)
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul] at h
    have htr : 0 < X.trace := lt_of_le_of_ne hX.trace_nonneg (Ne.symm (mt hX.trace_eq_zero_iff.mp hne))
    have ht : 0 < t := by linarith
    have hnorm (i : Fin m) : frobInner (affineMeasurement (B i)) (t⁻¹ • X) = 1 := by
      rw [frobInner_comm, frobInner_smul_left, frobInner_comm, hB, inv_mul_cancel₀ ht.ne']
    refine ⟨t⁻¹ • X, ⟨hX.smul (inv_nonneg.mpr ht.le), fun i hi => ?_⟩, ?_⟩
    · simpa [B, hi] using hnorm i
    · simpa [B] using hnorm j
  · rintro ⟨X, hX, he⟩
    have hfull (i : Fin m) : frobInner (affineMeasurement (B i)) X = 1 := by
      by_cases hij : i.val = j.val
      · simpa [B, hij] using he
      · simpa [B, hij] using hX.2 i hij
    refine ⟨X, hX.1, ?_, frobInner A X, fun i => ?_⟩
    · rintro rfl
      simp [frobInner] at he
    · have h := (hfull i).trans he.symm
      rw [ha, ha, add_right_inj] at h
      exact mul_left_cancel₀ (by positivity : Real.sqrt 2 ≠ 0) h
/-- A normalized background witness has positive trace whenever a background
measurement remains after deletion. -/
theorem cavity_trace_pos {d m : ℕ} {z : Fin m → RowNoise d} {k : ℕ}
    (hm : 2 ≤ m) (_hk : k < m) {X : Mat d} (hX : X ∈ cavityWitnesses z k) :
    0 < X.trace := by
  have hne : X ≠ 0 := by
    rintro rfl
    let i : Fin m := if k = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hi : i.val ≠ k := by
      dsimp [i]
      by_cases h : k = 0
      · simp [h]
      · simp [h, Ne.symm h]
    have h := hX.2 i hi
    simp [frobInner] at h
  exact lt_of_le_of_ne hX.1.trace_nonneg (Ne.symm (mt hX.1.trace_eq_zero_iff.mp hne))

theorem goodCavity_update {d m : ℕ} (z : Fin m → RowNoise d) (i : Fin m) (w : RowNoise d) :
    goodCavity (Function.update z i w) i.val ↔ goodCavity z i.val := by
  have he (j : Fin m) :
      (if j.val = i.val then (0 : Mat d) else affineMeasurement (hybridRows (Function.update z i w) i.val j)) =
      (if j.val = i.val then 0 else affineMeasurement (hybridRows z i.val j)) := by
    by_cases h : j = i
    · simp [h]
    · simp [show j.val ≠ i.val from fun e => h (Fin.ext e), hybridRows, Function.update_of_ne h]
  unfold goodCavity
  simp_rw [he]

theorem cavityWitnesses_update {d m : ℕ} (z : Fin m → RowNoise d) (i : Fin m) (w : RowNoise d) :
    cavityWitnesses (Function.update z i w) i.val = cavityWitnesses z i.val := by
  ext X
  unfold cavityWitnesses
  simp only [Set.mem_ofPred_eq]
  have he (j : Fin m) (hj : j.val ≠ i.val) :
      hybridRows (Function.update z i w) i.val j = hybridRows z i.val j := by
    simp only [hybridRows, Function.update_of_ne (fun h => hj (congrArg Fin.val h))]
  constructor <;> rintro ⟨hp, hh⟩ <;> refine ⟨hp, fun j hj => ?_⟩
  · simpa only [he j hj] using hh j hj
  · rw [he j hj]
    exact hh j hj

private theorem insertedProb_eq_flux_of_level {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (i : Fin m)
    (F : RowNoise d → Mat d) (f : RowNoise d → Mat d → ℝ)
    (hF : Continuous F) (hf : ∀ z, Continuous (f z))
    (he : ∀ (z : RowNoise d) (g : Fin d → ℝ) (X : Mat d), 0 < radiusSq z.1 →
      0 < radiusSq g → 0 < X.trace →
      (frobInner (affineMeasurement (F (Real.sqrt (radiusSq g) • unitDir z.1, z.2))) X = 1 ↔
        f z X = (radiusSq g)⁻¹)) :
    goodInsertedProb F m i.val = insertionFlux f m i.val := by
  classical
  let E := {z : Fin m → RowNoise d | goodCavity z i.val ∧
    commonLevel (fun j => if j.val = i.val then F (z j) else hybridRows z i.val j)}
  let rows (z : Fin m → RowNoise d) (j : Fin m) :=
    if j.val = i.val then F (z j) else hybridRows z i.val j
  have hrows : Continuous rows := by
    apply continuous_pi
    intro j
    dsimp only [rows, hybridRows]
    split_ifs <;> fun_prop [rankOneRow, oneLegRow, traceAxis, oneLegScale, traceCoordinate,
      tracelessGaussian, canonicalGaussian, radiusSq, Matrix.vecMulVec]
  let _ : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hE : MeasurableSet E := (measurableSet_goodCavity d m i.val).inter
    ((measurableSet_commonLevel d m).preimage hrows.measurable)
  let T := resampleRowRadius (d := d) i
  have hp := measurePreserving_resampleRowRadius hd i
  have hET : MeasurableSet (T ⁻¹' E) := hE.preimage hp.measurable
  change (noiseLaw d m).real E = _
  rw [measureReal_def, ← hp.measure_preimage hE.nullMeasurableSet, Measure.prod_apply hET,
    ← integral_toReal (measurable_measure_prodMk_left hET).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  unfold insertionFlux
  have hev : MeasurePreserving (fun z : Fin m → RowNoise d => (z i).1)
      (noiseLaw d m) (standardPointLaw d) :=
    measurePreserving_fst.comp (measurePreserving_eval _ i)
  apply integral_congr_ae
  filter_upwards [hev.quasiMeasurePreserving.ae (ae_standardPoint_radius_pos hd)] with z hz
  simp only [dite_eq_left i.isLt, Fin.eta]
  by_cases hg : goodCavity z i.val
  · rw [ite_eq_left hg, intervalMass_eq_hit hd (cavity_compact hd hm i.isLt hg).1
      (cavity_compact hd hm i.isLt hg).2 (hf _)]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [ae_standardPoint_radius_pos hd] with g hgr
    let w : RowNoise d := (Real.sqrt (radiusSq g) • unitDir (z i).1, (z i).2)
    let z' := Function.update z i w
    have hg' : goodCavity z' i.val := (goodCavity_update z i w).2 hg
    change (goodCavity z' i.val ∧ commonLevel
      (fun j => if j.val = i.val then F (z' j) else hybridRows z' i.val j)) ↔ _
    rw [and_iff_right hg']
    have hirow : (fun j : Fin m => if j.val = i.val then F (z' j) else hybridRows z' i.val j) =
        (fun j => if j.val = i.val then F w else hybridRows z' i.val j) := by
      funext j
      by_cases h : j = i
      · simp [h, z']
      · simp [show j.val ≠ i.val from fun e => h (Fin.ext e)]
    rw [hirow, commonLevel_iff_affine_insertion hm i (F w) hg', cavityWitnesses_update]
    apply exists_congr
    intro X
    apply and_congr_right
    intro hX
    exact he (z i) g X hz hgr (cavity_trace_pos hm i.isLt hX)
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hg h))]
    have hEmpty : Prod.mk z ⁻¹' (T ⁻¹' E) = ∅ := by
      ext g
      change (_ ∧ _) ↔ False
      exact iff_false_intro fun h => hg ((goodCavity_update z i _).mp h.1)
    rw [hEmpty, measure_empty, ENNReal.toReal_zero]

private def resampledRow {d : ℕ} (z : RowNoise d) (g : Fin d → ℝ) : RowNoise d :=
  (Real.sqrt (radiusSq g) • unitDir z.1, z.2)

private lemma resampled_radiusSq {d : ℕ} {z : RowNoise d} {g : Fin d → ℝ} (hz : 0 < radiusSq z.1) :
    radiusSq (resampledRow z g).1 = radiusSq g := by
  have hdot (x : Fin d → ℝ) : radiusSq x = x ⬝ᵥ x := by simp only [radiusSq, dotProduct, sq]
  have hn : unitDir z.1 ⬝ᵥ unitDir z.1 = 1 := by
    rw [unitDir, smul_dotProduct, dotProduct_smul, ← hdot, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hz.le, inv_mul_cancel₀ hz.ne']
  rw [hdot, resampledRow, smul_dotProduct, dotProduct_smul, hn, smul_eq_mul, smul_eq_mul,
    mul_one, ← sq]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma eval_affine_scaled {d : ℕ} (hd : 0 < d) (R s : ℝ) (H X : Mat d) :
    frobInner (affineMeasurement (traceCoordinate d R • traceAxis d + s • H)) X =
      R * (X.trace / d) + Real.sqrt 2 * s * frobInner H X := by
  simp only [affineMeasurement, frobInner_add_left, frobInner_smul_left, traceCoordinate,
    traceAxis, frobInner_one_left]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have he (D : ℝ) (hD : 0 < D) : Real.sqrt 2 * ((R-D)/(Real.sqrt 2*Real.sqrt D)) *
        (Real.sqrt D)⁻¹ = (R-D)/D := by
    field_simp [ne_of_gt hD, (Real.sqrt_pos.mpr hD).ne', (by positivity : Real.sqrt 2 ≠ 0)]
    rw [Real.sq_sqrt hD.le, mul_comm]
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  linear_combination (X.trace) * he d hD - (X.trace) * mul_inv_cancel₀ hD.ne'

private lemma oneLeg_resampled_level {d : ℕ} (hd : 0 < d) {z : RowNoise d} {g : Fin d → ℝ}
    (hz : 0 < radiusSq z.1) (hg : 0 < radiusSq g) {X : Mat d} (hX : 0 < X.trace) :
    frobInner (affineMeasurement (oneLegRow (resampledRow z g))) X = 1 ↔
      oneLegInverseLevel z X = (radiusSq g)⁻¹ := by
  let R := radiusSq g
  let b := Real.sqrt (2 * radiusSq z.2.1) / d * frobInner (tracelessGaussian z.2.2) X
  have hc : 0 < X.trace / (d : ℝ) := by positivity
  have hr : 0 < R := hg
  have hh := oneLeg_positive_root (b := b) (inv_pos.mpr hr) hc
  change _ ↔ ((b + Real.sqrt (b^2 + 4*(X.trace / d))) / 2)^2 = R⁻¹
  rw [eq_comm (b := R⁻¹), ← hh, oneLegRow, eval_affine_scaled hd, resampled_radiusSq hz, oneLegScale]
  change R * (X.trace/d) + Real.sqrt 2 * (Real.sqrt (R * radiusSq z.2.1) / d) *
    frobInner (tracelessGaussian z.2.2) X = 1 ↔ _
  rw [Real.sqrt_inv, Real.sqrt_mul hr.le]
  have he : Real.sqrt 2 * (Real.sqrt R * Real.sqrt (radiusSq z.2.1) / d) *
      frobInner (tracelessGaussian z.2.2) X = Real.sqrt R * b := by
    dsimp [b]
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [he, eq_comm (a := R⁻¹)]
  conv_rhs => rw [← mul_right_inj' hr.ne', mul_inv_cancel₀ hr.ne', mul_add]
  have hmul : R * (b * (Real.sqrt R)⁻¹) = Real.sqrt R * b := by
    nth_rewrite 1 [← Real.sq_sqrt hr.le]
    field_simp
  rw [hmul]
private theorem true_resampled_level {d : ℕ} (z : RowNoise d) (g : Fin d → ℝ) (X : Mat d)
    (hg : 0 < radiusSq g) :
    frobInner (affineMeasurement (rankOneRow (resampledRow z g).1)) X = 1 ↔
      trueInverseLevel z X = (radiusSq g)⁻¹ := by
  rw [affineMeasurement, frobInner_add_left, frobInner_one_left, frobInner_smul_left,
    rankOne_evaluation, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, add_sub_cancel]
  have hn : z.1 ⬝ᵥ z.1 = radiusSq z.1 := by simp only [radiusSq, dotProduct, sq]
  simp only [resampledRow, unitDir, hn, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hs : ∀ x : Fin d → ℝ, Real.sqrt (radiusSq x) ^ 2 = radiusSq x := fun x =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he (a : ℝ) : Real.sqrt (radiusSq g) *
      ((Real.sqrt (radiusSq z.1))⁻¹ * (Real.sqrt (radiusSq g) *
        ((Real.sqrt (radiusSq z.1))⁻¹ * a))) =
        radiusSq g * ((radiusSq z.1)⁻¹ * a) := by
    calc
      _ = (Real.sqrt (radiusSq g))^2 * ((Real.sqrt (radiusSq z.1))⁻¹^2 * a) := by ring
      _ = _ := by rw [hs, inv_pow, hs]
  rw [he]
  change radiusSq g * trueInverseLevel z X = 1 ↔ _
  rw [mul_comm]
  simpa only [one_div] using (eq_div_iff hg.ne' : trueInverseLevel z X = 1 / radiusSq g ↔ _).symm

private theorem full_resampled_level {d : ℕ} (hd : 0 < d) (z : RowNoise d) (g : Fin d → ℝ) (X : Mat d)
    (hz : 0 < radiusSq z.1) (hg : 0 < radiusSq g) :
    frobInner (affineMeasurement (fullRadialRow (resampledRow z g))) X = 1 ↔
      fullInverseLevel z X = (radiusSq g)⁻¹ := by
  rw [fullRadialRow, eval_affine_scaled hd, resampled_radiusSq hz]
  change radiusSq g * (X.trace / d) + Real.sqrt 2 * fullRadialScale d (radiusSq g) *
      frobInner (tracelessGaussian z.2.2) X = 1 ↔ _
  have he : radiusSq g * (X.trace / d) + Real.sqrt 2 * fullRadialScale d (radiusSq g) *
      frobInner (tracelessGaussian z.2.2) X = fullInverseLevel z X * radiusSq g := by
    unfold fullRadialScale fullInverseLevel
    ring
  rw [he]
  simpa only [one_div] using (eq_div_iff hg.ne' : fullInverseLevel z X = 1 / radiusSq g ↔ _).symm

/-- Disintegrate only the inserted radius. The image of a nonempty compact convex
cavity under each continuous inverse-level function is a closed interval. Its mass
is the CDF difference (the inverse-chi-square has no atoms); the statement also
covers infeasible empty cavities. -/
theorem conditional_interval_formula {d m k : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (hk : k < m) :
    goodInsertedProb (fun z : RowNoise d => rankOneRow z.1) m k =
        insertionFlux (trueInverseLevel (d := d)) m k ∧
    goodInsertedProb (fullRadialRow (d := d)) m k =
        insertionFlux (fullInverseLevel (d := d)) m k ∧
    goodInsertedProb (oneLegRow (d := d)) m k =
        insertionFlux (oneLegInverseLevel (d := d)) m k := by
  let i : Fin m := ⟨k, hk⟩
  refine ⟨insertedProb_eq_flux_of_level hd hm i _ _ ?_ ?_ ?_,
    insertedProb_eq_flux_of_level hd hm i _ _ ?_ ?_ ?_,
    insertedProb_eq_flux_of_level hd hm i _ _ ?_ ?_ ?_⟩
  · fun_prop [rankOneRow, Matrix.vecMulVec]
  · intro z
    unfold trueInverseLevel Matrix.mulVec dotProduct
    fun_prop
  · exact fun z g X _ hg _ => true_resampled_level z g X hg
  · fun_prop [fullRadialRow, fullRadialScale, traceCoordinate, traceAxis, tracelessGaussian,
      canonicalGaussian, radiusSq]
  · intro z
    unfold fullInverseLevel
    simp only [frobInner_eq_sum]
    fun_prop
  · exact fun z g X hz hg _ => full_resampled_level hd z g X hz hg
  · fun_prop [oneLegRow, oneLegScale, traceCoordinate, traceAxis, tracelessGaussian,
      canonicalGaussian, radiusSq]
  · intro z
    unfold oneLegInverseLevel
    simp only [frobInner_eq_sum]
    fun_prop
  · exact fun _ _ _ hz hg hX => oneLeg_resampled_level hd hz hg hX

end Conditioning

/-! ## Signed angular and radial responses on the same cavity -/

/-- Feasibility response to restoring the genuine direction while holding the two
radial factors equal. -/
def angularFlux (d m k : ℕ) : ℝ :=
  insertionFlux (trueInverseLevel (d := d)) m k -
    insertionFlux (fullInverseLevel (d := d)) m k

/-- Feasibility response to freeing the second radial factor while keeping Gaussian angles. -/
def ghostFlux (d m k : ℕ) : ℝ :=
  insertionFlux (oneLegInverseLevel (d := d)) m k -
    insertionFlux (fullInverseLevel (d := d)) m k

private theorem restrict_probability_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A B G : Set Ω) (hg : MeasurableSet G) :
    |(μ.real A - μ.real B) - (μ.real (G ∩ A) - μ.real (G ∩ B))| ≤ μ.real Gᶜ := by
  have ha := measureReal_inter_add_sdiff (μ := μ) (s := A) hg
  have hb := measureReal_inter_add_sdiff (μ := μ) (s := B) hg
  rw [Set.inter_comm A G] at ha
  rw [Set.inter_comm B G] at hb
  have hau : μ.real (A \ G) ≤ μ.real Gᶜ := measureReal_mono (fun _ hx => hx.2)
  have hbu : μ.real (B \ G) ≤ μ.real Gᶜ := measureReal_mono (fun _ hx => hx.2)
  exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := μ) (s := A \ G)],
    by linarith [measureReal_nonneg (μ := μ) (s := B \ G)]⟩

/-- Both insertion events are coupled on the same complement of the good cavity.
Their signed difference there has magnitude at most the probability of that complement. -/
theorem bad_cavity_difference_bound {d m k : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (hk : k < m) :
    |(hybridProb d m (k+1) - hybridProb d m k) -
        (angularFlux d m k - ghostFlux d m k)| ≤ badCavityProb d m k := by
  have h := conditional_interval_formula hd hm hk
  rw [← true_insertedProb, ← oneLeg_insertedProb]
  simp only [angularFlux, ghostFlux, ← h.1, ← h.2.1, ← h.2.2]
  simp only [sub_sub_sub_cancel_right]
  classical
  let A : Set (Fin m → RowNoise d) := {z | commonLevel
    (fun i => if i.val = k then rankOneRow (z i).1 else hybridRows z k i)}
  let B : Set (Fin m → RowNoise d) := {z | commonLevel
    (fun i => if i.val = k then oneLegRow (z i) else hybridRows z k i)}
  let G : Set (Fin m → RowNoise d) := {z | goodCavity z k}
  exact restrict_probability_error (noiseLaw d m) A B G (measurableSet_goodCavity d m k)

/-- Telescoping leaves the signs inside the sum. -/
theorem hybrid_telescope (d m : ℕ) :
    ∑ k ∈ Finset.range m, (hybridProb d m (k+1) - hybridProb d m k) =
      hybridProb d m m - hybridProb d m 0 := by
  exact Finset.sum_range_sub (hybridProb d m) m

/-- The full signed comparison at a fixed number of rows. -/
def signedResponse (d m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (angularFlux d m k - ghostFlux d m k)

/-- Historical zero-balance conjecture, now subject to a proposed counterexample. -/
def SignedAngularGhostBalance (m : ℕ → ℕ) : Prop :=
  Tendsto (fun d => signedResponse d (m d)) atTop (𝓝 0)

/-- Finite telescoping error between the two actual endpoints and the sum of signed
scalar interval responses. -/
theorem comparison_error_le {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (hdm : d ≤ m) :
    |(actualProb d m - oneLegProb d m) -
        ∑ k ∈ Finset.range m, (angularFlux d m k - ghostFlux d m k)| ≤
      ∑ k ∈ Finset.range m, badCavityProb d m k := by
  rw [← hybridProb_all hd hdm, ← hybridProb_zero, ← hybrid_telescope, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk =>
    bad_cavity_difference_bound hd hm (Finset.mem_range.mp hk))

/-- The signed sum tracks the actual difference of fitting probabilities up to a
vanishing error, at every critical offset. -/
theorem comparison_remainder_tendsto_zero {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    Tendsto (fun d => (actualProb d (m d) - oneLegProb d (m d)) -
      ∑ k ∈ Finset.range (m d), (angularFlux d (m d) k - ghostFlux d (m d) k)) atTop (𝓝 0) := by
  have hb := badCavity_sum_tendsto_zero hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hb.neg) hb
  · filter_upwards [hm.eventually_admissible, eventually_ge_atTop 2] with d hd h2
    exact (abs_le.mp (comparison_error_le hd.1 (h2.trans hd.2) hd.2)).1
  · filter_upwards [hm.eventually_admissible, eventually_ge_atTop 2] with d hd h2
    exact (abs_le.mp (comparison_error_le hd.1 (h2.trans hd.2) hd.2)).2

/-- At critical scale, vanishing of the signed replacement sum is equivalent to
agreement of the actual and one-leg fitting probabilities. -/
theorem signed_balance_iff_endpoint_comparison {m : ℕ → ℕ} {α : ℝ} (hm : CriticalScale m α) :
    Tendsto (fun d => ∑ k ∈ Finset.range (m d),
      (angularFlux d (m d) k - ghostFlux d (m d) k)) atTop (𝓝 0) ↔
    Tendsto (fun d => actualProb d (m d) - oneLegProb d (m d)) atTop (𝓝 0) := by
  have he := comparison_remainder_tendsto_zero hm
  constructor
  · intro hs
    simpa using he.add hs
  · intro hp
    simpa using hp.sub he

end EllipsoidFitting.CriticalCLT
