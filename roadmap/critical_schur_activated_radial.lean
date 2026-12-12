import roadmap.critical_schur_root_radial
import roadmap.critical_schur_weighted_stem

open MeasureTheory Matrix
open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.VerticalPolynomial
open EllipsoidFitting.Graph Quantitative ProperRecursion CompressedLiftGram OriginalEstimatesProof
  VerticalLongFiniteCoefficients VerticalLongNormalOccupied VerticalTailVariance
  FreshBoundaryCovariance MPInsertion.GaussianIBP RemainingScaffold.InitialInsertion
  RemainingScaffold.VerticalLong.SingleHitDefect RemainingScaffold.FreshQuadraticGate
  VerticalRootPairWick.OriginalSourceOpening RadialGaussianStein HorizontalSourceMoments

/-- The actual radial branch of the newest-root response has a bounded row-vector second
moment, geometrically decreasing with vertical depth. All sample rows are included. -/
theorem activated_radial_vector_second {d m : ℕ} (hd : 0< d) {γ : ℝ} (hg : 0≤γ)
    (hcal : ((m+1:ℕ):ℝ)/(d:ℝ)^2 ≤ γ/2) (hsize : ((m+1:ℕ):ℝ) ≤ (d:ℝ)^2)
    (K : ℕ) (f : DerivationTree→₀ ℝ) (hf : ∀t∈f.support,Cactus.Proper t)
    (hm : orderedMass γ f≤1) (l : ℕ) :
    let H := sourceMap (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f) (newestRootDepth l)
    (∫v, ∑i,(rootRadialCoordinates H v i)^2 ∂gaussianSample d (m+1)) ≤ 6656*γ^l := by
  intro H
  let P := initialRootWeightedSource d H
  let W := fun τ => initialRootExclusionWeight d (frameOf (newestRootDepth l) τ)
  let X (w : Fin m→ Fin d→ℝ) := evaluateFramed w P
  let F (w : Fin m→ Fin d→ℝ) := frobInner (X w) (X w)
  have he (w : Fin m→ Fin d→ℝ) : X w = weightedLevel w (newestRootDepth l) W
      (properHorizontalPolynomial (activationCoefficients K) (12*K+2) f) := by
    change evaluateFramed w (weightedSourceCombination (initialRootExclusionWeight d) H) = _
    rw [evaluate_weightedSourceCombination]
    unfold H weightedHorizontalEvaluation sourceMap
    rw [Finsupp.linearCombination_mapDomain]
    cases l <;> rfl
  have hmcal : (m:ℝ)/(d:ℝ)^2 ≤ γ/2 :=
    (div_le_div_of_nonneg_right (by norm_num : (m:ℝ) ≤ ((m+1:ℕ):ℝ)) (sq_nonneg _)).trans hcal
  have hF : (∫w,F w ∂gaussianSample d m) ≤ 128*d*γ^l := by
    dsimp only [F]
    simp_rw [he]
    have h := activated_weighted_stem_second (K:=K) hd hg hmcal f hf hm (newestRootDepth l) W
      (by norm_num : (0:ℝ)≤2) (fun τ => initialRootExclusionWeight_abs_le _ _)
    rw [show (newestRootDepth l).elim 0 (fun k=>k+1)=l by cases l <;> rfl] at h
    exact h.trans_eq (by ring)
  have hq (i : Fin (m+1)) (v : Fin (m+1)→ Fin d→ℝ) : rootRadialCoordinates H v i =
      (v i ⬝ᵥ v i-1)*(v i ⬝ᵥ (X (deleteRow i v) *ᵥ v i)) := by
    have hh : actualFreshCoefficient (initialRootWeightedSource d H) v i =
        (v i) ⬝ᵥ (X (deleteRow i v) *ᵥ v i) := signedRootPairFresh_eq_deleted_quadratic _ v i
    rw [rootRadialCoordinates,hh,sqRadius_eq_dot]
  simp_rw [hq]
  rw [integral_finsetSum _ fun i _ => ((deleted_radial_quadratic_poly i P).pow 2).integrable]
  have hi (i : Fin (m+1)) := (radial_deleted_source_joint hd i P).trans
    (mul_le_mul_of_nonneg_left hF (by positivity : 0≤52/(d:ℝ)^3))
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _=>hi i).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hd' : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  exact (mul_le_mul_of_nonneg_right hsize (by positivity)).trans_eq (by field_simp;ring)

end EllipsoidFitting.Roadmap.VerticalPolynomial
