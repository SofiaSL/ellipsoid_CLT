import Ellipsoid.CLT.models

/-! # A restricted fitting event for the critical window -/

noncomputable section

open MeasureTheory Matrix

namespace EllipsoidFitting.CriticalCLT

/-- The section of the capped PSD cone after imposing the first `l` homogeneous
equations. The operator cap scales with the trace, and the origin belongs to
every section. -/
def InSectionCone {d m : ℕ} (v : Fin m → Fin d → ℝ) (l : ℕ) (X : Mat d) : Prop :=
  X.PosSemidef ∧
    (((10 : ℝ) * X.trace) • (1 : Mat d) - (d : ℝ) • X).PosSemidef ∧
    ∀ i : Fin m, i.val < l → v i ⬝ᵥ (X *ᵥ v i) = (1 - 4 / (d : ℝ)) * X.trace

/-- A homogeneous fit with a trace-one witness and operator norm at most `10 / d`.
For a PSD witness the operator bound is the matrix inequality `d X ≤ 10 I`. -/
def CappedFit {d m : ℕ} (v : Fin m → Fin d → ℝ) : Prop :=
  ∃ X : Mat d, X.PosSemidef ∧ X.trace = 1 ∧
    ((10 : ℝ) • (1 : Mat d) - (d : ℝ) • X).PosSemidef ∧
    ∀ i, v i ⬝ᵥ (X *ᵥ v i) = 1 - 4 / (d : ℝ)

/-- Project the closed set of clouds and their capped witnesses onto the cloud. -/
theorem measurableSet_cappedFit (d m : ℕ) :
    MeasurableSet {v : Fin m → Fin d → ℝ | CappedFit v} := by
  let C : Set ((Fin m → Fin d → ℝ) × Mat d) :=
    {p | p.2.PosSemidef} ∩ ({p | p.2.trace = 1} ∩
      ({p | ((10 : ℝ) • (1 : Mat d) - (d : ℝ) • p.2).PosSemidef} ∩
      ⋂ i, {p | p.1 i ⬝ᵥ (p.2 *ᵥ p.1 i) = 1 - 4 / (d : ℝ)}))
  have hC : IsClosed C := by
    have hc : Continuous (fun p : (Fin m → Fin d → ℝ) × Mat d =>
        (10 : ℝ) • (1 : Mat d) - (d : ℝ) • p.2) := by fun_prop
    refine (isClosed_setOfPred_posSemidef.preimage continuous_snd).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_setOfPred_posSemidef.preimage hc).inter
          (isClosed_iInter fun i => isClosed_eq ?_ continuous_const)))
    have hi : Continuous (fun p : (Fin m → Fin d → ℝ) × Mat d => p.1 i) :=
      (continuous_apply i).comp continuous_fst
    exact hi.dotProduct (continuous_snd.matrix_mulVec hi)
  have hset : {v : Fin m → Fin d → ℝ | CappedFit v} = Prod.fst '' C := by
    ext v
    simp [CappedFit, C]
  rw [hset]
  obtain ⟨K, hK, e⟩ :=
    (isSigmaCompact_univ.of_isClosed_subset hC (Set.subset_univ C)).image continuous_fst
  rw [← e]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- For `d > 4` the prescribed common level is positive, so the witness can be
rescaled to solve all equations at level one. -/
theorem CappedFit.hasEllipsoidFit {d m : ℕ} {v : Fin m → Fin d → ℝ}
    (hv : CappedFit v) (hd : 4 < d) : HasEllipsoidFit v := by
  obtain ⟨X, hX, _, _, heq⟩ := hv
  have hlevel : 0 < 1 - 4 / (d : ℝ) := by
    have h : (4 : ℝ) < d := by exact_mod_cast hd
    exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < d)).mpr h)
  refine ⟨(1 - 4 / (d : ℝ))⁻¹ • X, hX.smul (inv_nonneg.mpr hlevel.le), fun i => ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, heq i, inv_mul_cancel₀ hlevel.ne']

end EllipsoidFitting.CriticalCLT
