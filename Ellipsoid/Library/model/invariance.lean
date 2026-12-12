import Mathlib
import Ellipsoid.Library.definitions

/-! # Invariance -/

section

open Filter Topology MeasureTheory
namespace EllipsoidFitting

end EllipsoidFitting

end

section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EllipsoidFitting

instance (d : ℕ) : IsProbabilityMeasure (gaussianPoint d) := by
  unfold gaussianPoint; infer_instance

instance (d m : ℕ) : IsProbabilityMeasure (gaussianSample d m) := by
  unfold gaussianSample; infer_instance

end EllipsoidFitting

end

section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-- `Mat d` (with the product topology) is σ-compact. -/
instance instSigmaCompactSpaceMat : SigmaCompactSpace (Mat d) :=
  inferInstanceAs (SigmaCompactSpace (Fin d → Fin d → ℝ))

/-- σ-compact sets in a Hausdorff space with opens-measurable σ-algebra are measurable. -/
private theorem isSigmaCompact_measurableSet {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X] {s : Set X}
    (hs : IsSigmaCompact s) : MeasurableSet s := by
  obtain ⟨K, hK, rfl⟩ := hs
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

/-- The fitting event is (Borel) measurable.

Paper: Measurability of the fit event, implicit in Theorems 1.1/1.2. -/
theorem measurableSet_hasEllipsoidFit (d m : ℕ) :
    MeasurableSet {v : Fin m → Fin d → ℝ | HasEllipsoidFit v} := by
  set C : Set ((Fin m → Fin d → ℝ) × Mat d) :=
    {p | p.2.PosSemidef} ∩ ⋂ i, {p | p.1 i ⬝ᵥ (p.2 *ᵥ p.1 i) = 1} with hC
  have hCc : IsClosed C := by
    refine IsClosed.inter (Matrix.posSemidef_is_closed.preimage continuous_snd)
      (isClosed_iInter fun i => isClosed_eq ?_ continuous_const)
    have h1 : Continuous fun p : (Fin m → Fin d → ℝ) × Mat d => p.1 i :=
      (continuous_apply i).comp continuous_fst
    exact h1.dotProduct (continuous_snd.matrix_mulVec h1)
  have hS : {v : Fin m → Fin d → ℝ | HasEllipsoidFit v} = Prod.fst '' C := by
    ext v
    simp [HasEllipsoidFit, IsFittingEllipsoid, hC]
  rw [hS]
  exact isSigmaCompact_measurableSet
    ((isSigmaCompact_univ.of_isClosed_subset hCc (Set.subset_univ _)).image continuous_fst)

end EllipsoidFitting

end

section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ}

/-- Transport along a linear map, valid for *any* `B`: if the points `B vᵢ` lie on the
ellipsoid `Λ`, then the points `vᵢ` lie on `Bᵀ Λ B`. -/
private theorem hasEllipsoidFit_of_mulVec (B : Mat d) {v : Fin m → Fin d → ℝ}
    (h : HasEllipsoidFit (fun i => B *ᵥ v i)) : HasEllipsoidFit v := by
  obtain ⟨Λ, hΛ, hfit⟩ := h
  refine ⟨Bᵀ * Λ * B, ?_, fun i => ?_⟩
  · simpa only [conjTranspose_eq_transpose_of_trivial] using hΛ.conjTranspose_mul_mul_same B
  · have h1 := hfit i
    rwa [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Scale invariance: `HasEllipsoidFit (c • v) ↔ HasEllipsoidFit v` for `c ≠ 0`
(`Λ ↦ Λ / c²`). -/
theorem hasEllipsoidFit_smul_iff {c : ℝ} (hc : c ≠ 0) (v : Fin m → Fin d → ℝ) :
    HasEllipsoidFit (c • v) ↔ HasEllipsoidFit v := by
  have hv : ∀ (a : ℝ) (w : Fin m → Fin d → ℝ), a • w = fun i => (a • (1 : Mat d)) *ᵥ w i := by
    intro a w
    funext i
    rw [smul_mulVec, one_mulVec, Pi.smul_apply]
  refine ⟨fun h => hasEllipsoidFit_of_mulVec (c • (1 : Mat d)) (by rwa [← hv]),
    fun h => hasEllipsoidFit_of_mulVec (c⁻¹ • (1 : Mat d)) ?_⟩
  rwa [← hv, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- `𝒩(0, I_d / d)` is the image of `𝒩(0, I_d)` under `x ↦ x / √d` (for every `d`; at `d = 0`
both sides are the Dirac mass at `0`). -/
theorem gaussianPoint_eq_map_smul :
    gaussianPoint d = (Measure.pi fun _ : Fin d => gaussianReal 0 1).map
      (fun x => (Real.sqrt d)⁻¹ • x) := by
  have hf : (fun x : Fin d → ℝ => (Real.sqrt d)⁻¹ • x) =
      fun x i => (fun y : ℝ => (Real.sqrt d)⁻¹ * y) (x i) := by
    funext x i
    rfl
  rw [hf, Measure.pi_map_pi (fun _ => by fun_prop)]
  unfold gaussianPoint
  congr 1
  funext i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

/-- The fitting probability under i.i.d. *standard* Gaussian points equals `fitProb`
(intro.tex:5).

Paper: Faithfulness check: "standard normal" (intro.tex:5) and 𝒩(0, I_d/d) (intro.tex:155) give the same theorem. -/
theorem fitProb_eq_std (hd : 0 < d) (m : ℕ) :
    fitProb d m = (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d => gaussianReal 0 1)
      {v | HasEllipsoidFit v} := by
  have hc : (Real.sqrt d)⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hd))
  have hpt : (fun _ : Fin m => gaussianPoint d) = fun _ : Fin m =>
      (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (fun x => (Real.sqrt d)⁻¹ • x) := by
    funext _
    exact gaussianPoint_eq_map_smul
  unfold fitProb gaussianSample
  rw [hpt, ← Measure.pi_map_pi (fun _ => by fun_prop),
    Measure.map_apply (by fun_prop) (measurableSet_hasEllipsoidFit d m)]
  congr 1
  ext v
  exact hasEllipsoidFit_smul_iff hc v

section euclidean

open WithLp
open scoped MatrixOrder

end euclidean

end EllipsoidFitting

end
