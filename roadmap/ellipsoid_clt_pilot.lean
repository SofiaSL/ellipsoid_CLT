import roadmap.ellipsoid_clt_capped

/-!
# The pilot section and its statistical dimension

Reserve the final block of equations. The pilot section uses only the preceding
equations. Its statistical dimension is the Gaussian mean of the variational
formula for squared projection length. We prove measurability of the event
that this dimension exceeds the size of the reserved block by a given margin.
-/

noncomputable section

open MeasureTheory Matrix ProbabilityTheory

namespace EllipsoidFitting.CriticalCLT

/-- Number of equations reserved for the final block. -/
def lastBlockSize (d : ℕ) : ℕ := ⌊(d : ℝ) * Real.log (d : ℝ) ^ (1000 : ℕ)⌋₊

/-- Squared projection length onto the cone after imposing the first `l` equations. -/
def prefixEnergy {d m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ) (H : Mat d) : ℝ :=
  sSup {q : ℝ | ∃ X : Mat d, InSectionCone v l X ∧
    q = 2 * frobInner H X - frobInner X X}

/-- The pilot section uses all equations preceding the reserved block. -/
def pilotEnergy {d m : ℕ} (v : Fin m → Fin d → ℝ) (H : Mat d) : ℝ :=
  prefixEnergy v (m - lastBlockSize d) H

/-- Statistical dimension of the pilot section, using an independent Gaussian matrix. -/
def pilotDimension {d m : ℕ} (v : Fin m → Fin d → ℝ) : ℝ :=
  ∫ z : RowNoise d, pilotEnergy v (canonicalGaussian z.2.2) ∂rowNoiseLaw d

/-- The pilot section has at least `ε d` dimensions of surplus. -/
def pilotSurplus (d m : ℕ) (ε : ℝ) : Set (Fin m → Fin d → ℝ) :=
  {v | (lastBlockSize d : ℝ) + ε * d ≤ pilotDimension v}

private theorem prefixValues_bounds {d m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ) (H : Mat d) :
    let S := {q : ℝ | ∃ X : Mat d, InSectionCone v l X ∧
      q = 2 * frobInner H X - frobInner X X}
    0 ∈ S ∧ frobInner H H ∈ upperBounds S := by
  refine ⟨⟨0, by simp [InSectionCone, PosSemidef.zero], ?_⟩, ?_⟩
  · simp [frobInner]
  rintro q ⟨X, _, rfl⟩
  have h := frobInner_self_nonneg (H - X)
  rw [frobInner_sub_right, frobInner_comm _ H, frobInner_comm _ X,
    frobInner_sub_right, frobInner_sub_right, frobInner_comm X H] at h
  linarith

/-- The zero matrix is feasible, and completing the square gives the upper bound. -/
theorem prefixEnergy_bounds {d m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ) (H : Mat d) :
    0 ≤ prefixEnergy v l H ∧ prefixEnergy v l H ≤ frobInner H H := by
  have h := prefixValues_bounds v l H
  exact ⟨le_csSup ⟨_, h.2⟩ h.1, csSup_le ⟨_, h.1⟩ h.2⟩

/-- The pilot energy is bounded by the squared norm of the objective. -/
theorem pilotEnergy_bounds {d m : ℕ} (v : Fin m → Fin d → ℝ) (H : Mat d) :
    0 ≤ pilotEnergy v H ∧ pilotEnergy v H ≤ frobInner H H :=
  prefixEnergy_bounds v (m - lastBlockSize d) H

private theorem lt_prefixEnergy_iff {d m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ) (H : Mat d) (b : ℝ) :
    b < prefixEnergy v l H ↔ ∃ X : Mat d, InSectionCone v l X ∧
      b < 2 * frobInner H X - frobInner X X := by
  have h := prefixValues_bounds v l H
  rw [prefixEnergy, lt_csSup_iff ⟨_, h.2⟩ ⟨_, h.1⟩]
  simp

/-- Each prefix section has a closed graph as the input points vary. -/
private theorem isClosed_prefixSection (d m l : ℕ) :
    IsClosed {p : (Fin m → Fin d → ℝ) × Mat d | InSectionCone p.1 l p.2} := by
  simp only [InSectionCone, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_setOfPred_posSemidef.preimage continuous_snd).inter
    ((isClosed_setOfPred_posSemidef.preimage (by fun_prop)).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq ?_ (by fun_prop)))
  have hi : Continuous (fun p : (Fin m → Fin d → ℝ) × Mat d => p.1 i) :=
    (continuous_apply i).comp continuous_fst
  exact hi.dotProduct (continuous_snd.matrix_mulVec hi)

/-- A strict superlevel set is a countable union of projections of closed sets,
obtained by putting a rational threshold between the level and the objective. -/
theorem measurable_prefixIntegrand (d m l : ℕ) :
    Measurable (fun p : (Fin m → Fin d → ℝ) × RowNoise d =>
      prefixEnergy p.1 l (canonicalGaussian p.2.2.2)) := by
  let E := (Fin m → Fin d → ℝ) × RowNoise d
  let F : E × Mat d → ℝ := fun p =>
    2 * frobInner (canonicalGaussian p.1.2.2.2) p.2 - frobInner p.2 p.2
  have hF : Continuous F := by
    unfold F frobInner canonicalGaussian E
    fun_prop
  let C (q : ℚ) : Set (E × Mat d) :=
    {p | InSectionCone p.1.1 l p.2} ∩ {p | (q : ℝ) ≤ F p}
  have hC (q : ℚ) : IsClosed (C q) :=
    ((isClosed_prefixSection d m l).preimage (show Continuous (fun p : E × Mat d =>
      (p.1.1, p.2)) by unfold E; fun_prop)).inter (isClosed_le continuous_const hF)
  apply measurable_of_Ioi
  intro b
  have he : {p : E | b < prefixEnergy p.1 l (canonicalGaussian p.2.2.2)} =
      ⋃ q : {q : ℚ // b < (q : ℝ)}, Prod.fst '' C q.val := by
    ext p
    rw [Set.mem_ofPred, lt_prefixEnergy_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨X, hX, hb⟩
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hb
      exact ⟨⟨q, hq⟩, (p, X), ⟨hX, hq'.le⟩, rfl⟩
    · rintro ⟨q, ⟨p, X⟩, ⟨hX, hq⟩, rfl⟩
      exact ⟨X, hX, q.property.trans_le hq⟩
  change MeasurableSet {p : E | b < prefixEnergy p.1 l (canonicalGaussian p.2.2.2)}
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  obtain ⟨K, hK, e⟩ :=
    (isSigmaCompact_univ.of_isClosed_subset (hC q.val) (Set.subset_univ _)).image continuous_fst
  rw [← e]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- All prefix energies are integrable in the independent Gaussian objective. -/
theorem integrable_prefixEnergy {d m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ) :
    Integrable (fun z : RowNoise d => prefixEnergy v l (canonicalGaussian z.2.2)) (rowNoiseLaw d) := by
  have hraw (i j : Fin d) : MemLp (fun z : RowNoise d => z.2.2 i j) 2 (rowNoiseLaw d) := by
    have hrow := measurePreserving_eval (fun _ : Fin d => standardPointLaw d) i
    have hcol : MeasurePreserving (fun g : Fin d → ℝ => g j) (standardPointLaw d)
        (gaussianReal 0 1) := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j
    have hmat : MeasurePreserving (fun z : RowNoise d => z.2.2) (rowNoiseLaw d)
        (Measure.pi fun _ : Fin d => standardPointLaw d) :=
      (measurePreserving_snd (μ := standardPointLaw d)).comp
        (measurePreserving_snd (μ := standardPointLaw d))
    exact IsGaussian.memLp_two_id.comp_measurePreserving (hcol.comp (hrow.comp hmat))
  have hentry (i j : Fin d) :
      MemLp (fun z : RowNoise d => canonicalGaussian z.2.2 i j) 2 (rowNoiseLaw d) :=
    ((hraw i j).add (hraw j i)).const_mul (2 : ℝ)⁻¹
  have hsq : Integrable (fun z : RowNoise d =>
      frobInner (canonicalGaussian z.2.2) (canonicalGaussian z.2.2)) (rowNoiseLaw d) := by
    simp_rw [frobInner_eq_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hentry i j).integrable_mul (hentry i j)
  exact hsq.mono_nonneg
    ((measurable_prefixIntegrand d m l).comp (measurable_prodMk_left (x := v))).aestronglyMeasurable
    (.of_forall fun z => (prefixEnergy_bounds v l _).1)
    (.of_forall fun z => (prefixEnergy_bounds v l _).2)

/-- The Gaussian average defining the pilot dimension is finite for every input cloud. -/
theorem integrable_pilotEnergy {d m : ℕ} (v : Fin m → Fin d → ℝ) :
    Integrable (fun z : RowNoise d => pilotEnergy v (canonicalGaussian z.2.2)) (rowNoiseLaw d) :=
  integrable_prefixEnergy v (m - lastBlockSize d)

/-- The event of a statistical dimension surplus is measurable in the input points. -/
theorem measurableSet_pilotSurplus (d m : ℕ) (ε : ℝ) : MeasurableSet (pilotSurplus d m ε) :=
  measurableSet_le measurable_const
    ((measurable_prefixIntegrand d m (m - lastBlockSize d)).stronglyMeasurable.integral_prod_right'
      (ν := rowNoiseLaw d)).measurable

end EllipsoidFitting.CriticalCLT
