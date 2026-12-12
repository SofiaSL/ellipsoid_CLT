import roadmap.critical_vertical
import roadmap.critical_row_alignment
import roadmap.critical_vertical_polynomial
import roadmap.critical_angular_distance
import roadmap.schatten_minkowski
import linalg.projection_variation

/-!
# Critical vertical tasks

This module collects the following parts, each in its own section:

- `critical_vertical_angular_deletion`: Exact row-deletion formula for the angular source pairing.
- `critical_vertical_angular_reference`: Angular-pairing moments when the symmetric test matrix is frozen.
- `critical_vertical_split`: Splitting the vertical moment hypothesis
- `critical_vertical_tasks`: Independent matrix and scalar estimates for the critical vertical error. The scalar keeps the signed pairing of the source and the collision base.
-/

/-! ## `critical_vertical_angular_deletion` -/

section

/-! Exact row-deletion formula for the angular source pairing. -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  RemainingScaffold.FreshQuadraticGate ProjectedIdentityRotation
open private u12_frobInner_projPerp_comm from proof.tracefree_polar

variable {d m : ℕ}

private theorem deleted_span_le (r : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ) :
    rankOneSpan (deleteRow r v) ≤ rankOneSpan v :=
  Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨r.succAbove i,rfl⟩)

private theorem deleted_gram_unit (r : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ)
    (hf : IsUnit (gramMatrix v).det) : IsUnit (gramMatrix (deleteRow r v)).det :=
  (isUnit_gram_iff_linearIndependent _).2
    (((isUnit_gram_iff_linearIndependent v).1 hf).comp _ (Fin.succAbove_right_injective (p:=r)))

/-- The inverse Gram diagonal is the sole coefficient in the rank-one change
of the projector. The two remaining factors use the deleted sample. -/
theorem projPerp_deleted_row (r : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ)
    (hf : IsUnit (gramMatrix v).det) (X : Mat d) :
    let w := deleteRow r v
    let x := v r
    let P := projPerp w
    projPerp v X = P X - (((gramMatrix v)⁻¹ r r) * (x ⬝ᵥ (P X *ᵥ x))) • P (vecMulVec x x) := by
  intro w x P
  let G := gramMatrix v
  let A := vecMulVec x x
  let q := x ⬝ᵥ (P X *ᵥ x)
  let e : Fin (m+1) → ℝ := Pi.single r 1
  let b := G⁻¹ *ᵥ e
  let Z := liftMap v b
  have hw := deleted_gram_unit r v hf
  have projP (B : Mat d) : projPerp v (P B) = projPerp v B := by
    change projPerp v (B-projS w B) = _
    rw [map_sub,projPerp_apply v (projS w B),projS_of_mem v hf (deleted_span_le r v (projS_mem w B)),sub_self,sub_zero]
  have qc : constraintMap v (P X) = q • e := by
    funext i
    refine Fin.succAboveCases r ?_ (fun j => ?_) i
    · simp [q,e,x,constraintMap_apply]
    · have h := congrFun (constraintMap_projPerp w hw X) j
      change constraintMap v (P X) (r.succAbove j) = _
      simpa [e,Pi.single_apply,Fin.succAbove_ne,Pi.smul_apply,w,P,deleteRow,constraintMap_apply] using h
  have hX : projPerp v X = P X - q • Z := by
    rw [←projP X,projPerp_apply v (P X),projS_apply,qc,Matrix.mulVec_smul,map_smul]
  have hcZ : constraintMap v Z = e := by
    rw [show Z = liftMap v (G⁻¹ *ᵥ e) from rfl,constraintMap_liftMap, Matrix.mulVec_mulVec]
    change (G*G⁻¹) *ᵥ e = e
    rw [Matrix.mul_nonsing_inv _ hf,Matrix.one_mulVec]
  have hwZ : constraintMap w Z = 0 := by
    funext j
    have h := congrFun hcZ (r.succAbove j)
    simpa [e,Pi.single_apply,Fin.succAbove_ne,w,deleteRow,constraintMap_apply] using h
  have hPZ : P Z = Z := by
    rw [show P Z = Z-projS w Z from rfl,projS_apply,hwZ,Matrix.mulVec_zero,map_zero,sub_zero]
  have hdel (j : Fin m) : P (vecMulVec (v (r.succAbove j)) (v (r.succAbove j))) = 0 := by
    change vecMulVec (w j) (w j) - projS w (vecMulVec (w j) (w j)) = 0
    exact sub_eq_zero.mpr (projS_of_mem w hw (Submodule.subset_span ⟨j,rfl⟩)).symm
  have hz : Z = b r • P A := by
    rw [←hPZ,show Z = _ from liftMap_apply v b,map_sum,Fin.sum_univ_succAbove _ r]
    simp [map_smul,hdel,A,x]
  have hb : b r = G⁻¹ r r := by simp [b,e]
  rw [hX,hz,hb,smul_smul,mul_comm q]

/-- The inverse Gram diagonal is exactly the reciprocal of the squared
distance of the omitted rank-one feature to the span of the other rows. -/
theorem inverse_gram_diagonal_mul_deleted_energy (r : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ)
    (hf : IsUnit (gramMatrix v).det) :
    let x := v r
    let R := projPerp (deleteRow r v) (vecMulVec x x)
    ((gramMatrix v)⁻¹ r r) * frobInner R R = 1 := by
  intro x R
  let w := deleteRow r v
  let A := vecMulVec x x
  let e : Fin (m+1) → ℝ := Pi.single r 1
  let Z := liftMap v ((gramMatrix v)⁻¹ *ᵥ e)
  have hc : constraintMap v Z = e := by
    rw [show Z = liftMap v _ from rfl,constraintMap_liftMap,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hf,Matrix.one_mulVec]
  have hq : x ⬝ᵥ (Z *ᵥ x) = 1 := by
    simpa [e,x,constraintMap_apply] using congrFun hc r
  have hw : constraintMap w Z = 0 := by
    funext j
    simpa [e,Pi.single_apply,Fin.succAbove_ne,w,deleteRow,constraintMap_apply] using congrFun hc (r.succAbove j)
  have hZ : projPerp w Z = Z := by
    rw [projPerp_apply,projS_apply,hw,Matrix.mulVec_zero,map_zero,sub_zero]
  have h := projPerp_deleted_row r v hf Z
  change projPerp v Z = projPerp w Z - ((gramMatrix v)⁻¹ r r * (x ⬝ᵥ ((projPerp w Z) *ᵥ x))) • R at h
  rw [projPerp_apply v Z,projS_of_mem v hf (liftMap_mem_rankOneSpan v _),sub_self,hZ,hq,mul_one] at h
  have h2 := congrArg (fun M : Mat d => frobInner M A) (sub_eq_zero.mp h.symm)
  rw [frobInner_vecMulVec_same_eq_quadratic,hq,frobInner_smul_left] at h2
  have hp : frobInner R A = frobInner R R := by
    rw [←projS_add_projPerp w A,frobInner_add_right,frobInner_comm R (projS w A),
      frobInner_projS_projPerp w (deleted_gram_unit r v hf) A A,zero_add]
  rw [hp] at h2
  exact h2.symm

/-- The first term in this exact same-sample increment has zero fresh-row
mean for the retained nonlinear source. The other term pairs two quadratic
forms of the inserted row and keeps the inverse Gram coefficient explicit. -/
theorem angular_pairing_increment (r : Fin (m+1)) (v : Fin (m+1) → Fin d → ℝ)
    (hf : IsUnit (gramMatrix v).det) (H₁ H₀ : Mat d) :
    let w := deleteRow r v
    let x := v r
    let Y := projPerp w (1:Mat d)
    frobInner (projPerp v (1:Mat d)) H₁ - frobInner Y H₀ =
      frobInner Y (H₁-H₀) - ((gramMatrix v)⁻¹ r r) * (x ⬝ᵥ (Y *ᵥ x)) *
        (x ⬝ᵥ ((projPerp w H₁) *ᵥ x)) := by
  intro w x Y
  rw [projPerp_deleted_row r v hf, frobInner_comm (_-_) H₁, frobInner_sub_right,
    frobInner_comm H₁ (_ • _), frobInner_smul_left, u12_frobInner_projPerp_comm w (deleted_gram_unit r v hf),
    frobInner_comm (vecMulVec _ _) _, frobInner_vecMulVec_same_eq_quadratic, frobInner_sub_right,
    frobInner_comm H₁ (projPerp w (1:Mat d))]
  ring

/-- After freezing the deleted source, the unweighted angular product
has conditional mean proportional to the old pairing, with two inverse
powers of dimension. -/
theorem frozen_row_angular_drift (hd : 0 < d) (w : Fin m → Fin d → ℝ)
    (hw : IsUnit (gramMatrix w).det) (H : Mat d) (hH : H.IsSymm) :
    let Y := projPerp w (1:Mat d)
    let P := projPerp w H
    (∫ x, (unitDir x ⬝ᵥ (Y *ᵥ unitDir x)) * (unitDir x ⬝ᵥ (P *ᵥ unitDir x)) ∂gaussianPoint d) =
      (2+Y.trace)*frobInner Y H / ((d:ℝ)*(d+2)) := by
  intro Y P
  have sy : Y.IsSymm := Matrix.isSymm_one.sub (projS_isSymm ..)
  have sp : P.IsSymm := hH.sub (projS_isSymm ..)
  have hP : projPerp w P = P := by
    rw [projPerp_apply w P,projS_apply,show constraintMap w P = 0 from constraintMap_projPerp w hw H,
      Matrix.mulVec_zero,map_zero,sub_zero]
  have t : P.trace = frobInner Y H := by
    rw [show frobInner Y H = _ from u12_frobInner_projPerp_comm w hw (1:Mat d) H,frobInner_one_left]
  have e : frobInner Y P = frobInner Y H := by
    rw [show frobInner Y P = _ from u12_frobInner_projPerp_comm w hw (1:Mat d) P,hP,frobInner_one_left,t]
  rw [integral_unitDir_quadratic_mul hd Y P sy sp,e,t]
  ring

/-- Multiplying by the squared distance of the new feature to the old span
removes the inverse Gram diagonal. The identity holds even if the insertion
is dependent, in which case the distance and both sides vanish. -/
theorem distance_mul_inserted_pairing (w : Fin m → Fin d → ℝ)
    (hw : IsUnit (gramMatrix w).det) (x : Fin d → ℝ) (H : Mat d) :
    let R := projPerp w (vecMulVec x x)
    let Y := projPerp w (1 : Mat d)
    frobInner R R * frobInner (projPerp (Fin.cons x w) 1) H =
      frobInner R R * frobInner Y H - (x ⬝ᵥ (Y *ᵥ x)) * (x ⬝ᵥ (projPerp w H *ᵥ x)) := by
  intro R Y
  let A := vecMulVec x x
  let v : Fin (m+1) → Fin d → ℝ := Fin.cons x w
  by_cases hA : A ∈ rankOneSpan w
  · have hz : R = 0 := sub_eq_zero.mpr (projS_of_mem w hw hA).symm
    have hq : x ⬝ᵥ (Y *ᵥ x) = 0 := by
      rw [← frobInner_vecMulVec_same_eq_quadratic, u12_frobInner_projPerp_comm w hw]
      change frobInner 1 R = 0
      rw [hz, frobInner_comm, frobInner_zero_left]
    simp [hz, hq, frobInner_zero_left]
  · have hv : IsUnit (gramMatrix v).det := by
      apply (isUnit_gram_iff_linearIndependent v).2
      have eq : (fun i => vecMulVec (v i) (v i)) =
          Fin.cons A (fun i => vecMulVec (w i) (w i)) := by
        funext i
        exact Fin.cases (by simp [v, A]) (fun j => by simp [v]) i
      rw [eq]
      exact ((isUnit_gram_iff_linearIndependent w).1 hw).finCons hA
    have hdw : deleteRow 0 v = w := by funext j; simp [deleteRow, v]
    have hx : v 0 = x := Fin.cons_zero ..
    have hinv := inverse_gram_diagonal_mul_deleted_energy 0 v hv
    have hstep := angular_pairing_increment 0 v hv H H
    simp only [hdw, hx] at hinv
    simp only [hdw, hx, sub_self] at hstep
    rw [frobInner_comm _ (0 : Mat d), frobInner_zero_left, zero_sub] at hstep
    change (gramMatrix v)⁻¹ 0 0 * frobInner R R = 1 at hinv
    change frobInner (projPerp v 1) H - frobInner Y H =
      -((gramMatrix v)⁻¹ 0 0 * (x ⬝ᵥ (Y *ᵥ x)) * (x ⬝ᵥ (projPerp w H *ᵥ x))) at hstep
    linear_combination frobInner R R * hstep -
      (x ⬝ᵥ (Y *ᵥ x)) * (x ⬝ᵥ (projPerp w H *ᵥ x)) * hinv

open private integrable_dirQuad_mul from proof.polynomial.angular

/-- For a fresh spherical feature, weighting the new projection pairing by
its squared distance to the old span produces an exact scalar recurrence.
The coefficient depends only on the dimension and the number of old rows. -/
theorem distance_weighted_angular_pairing (hd : 0 < d) (w : Fin m → Fin d → ℝ)
    (hw : IsUnit (gramMatrix (unitRows w)).det) (H : Mat d) (hH : H.IsSymm) :
    (∫ g, rowDistanceToSampleSq w g *
        frobInner (projPerp (Fin.cons (unitDir g) (unitRows w)) 1) H ∂gaussianPoint d) =
      (1 - (2*(m : ℝ)+d+2)/((d : ℝ)*(d+2))) * frobInner (projPerp (unitRows w) 1) H := by
  let Y := projPerp (unitRows w) (1 : Mat d)
  let P := projPerp (unitRows w) H
  have hD : Integrable (rowDistanceToSampleSq w) (gaussianPoint d) := by
    apply Integrable.of_bound (measurable_rowDistanceToSampleSq.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    exact ae_of_all _ fun g => by
      change ‖rowDistanceToSampleSq w g‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (rowDistanceToSampleSq_nonneg w g)]
      exact rowDistanceToSampleSq_le_one w g
  have hDmean : (∫ g, rowDistanceToSampleSq w g ∂gaussianPoint d) =
      1 - (2*(m : ℝ) + frobInner 1 (projS (unitRows w) 1))/((d : ℝ)*(d+2)) := by
    simpa only [rowDistanceToSampleSq, if_pos hw] using
      integral_projPerp_unitDir_energy hd (unitRows w) hw
  have hdist (g : Fin d → ℝ) : rowDistanceToSampleSq w g =
      let R := projPerp (unitRows w) (vecMulVec (unitDir g) (unitDir g)); frobInner R R := by
    simp only [rowDistanceToSampleSq, if_pos hw]
  have hpoint (g : Fin d → ℝ) := distance_mul_inserted_pairing (unitRows w) hw (unitDir g) H
  have hrw (g : Fin d → ℝ) : rowDistanceToSampleSq w g *
      frobInner (projPerp (Fin.cons (unitDir g) (unitRows w)) 1) H =
      rowDistanceToSampleSq w g * frobInner Y H -
        (unitDir g ⬝ᵥ (Y *ᵥ unitDir g)) * (unitDir g ⬝ᵥ (P *ᵥ unitDir g)) := by
    rw [hdist]
    exact hpoint g
  have hint : Integrable (fun g => (unitDir g ⬝ᵥ (Y *ᵥ unitDir g)) *
      (unitDir g ⬝ᵥ (P *ᵥ unitDir g))) (gaussianPoint d) :=
    integrable_dirQuad_mul hd Y P (Matrix.isSymm_one.sub (projS_isSymm ..))
    (hH.sub (projS_isSymm ..))
  have hprod : (∫ g, (unitDir g ⬝ᵥ (Y *ᵥ unitDir g)) *
      (unitDir g ⬝ᵥ (P *ᵥ unitDir g)) ∂gaussianPoint d) =
        (2 + Y.trace) * frobInner Y H / ((d : ℝ)*(d+2)) :=
    frozen_row_angular_drift hd (unitRows w) hw H hH
  have htrace : frobInner 1 (projS (unitRows w) 1) + Y.trace = (d : ℝ) := by
    rw [← frobInner_one_left Y, ← frobInner_add_right, projS_add_projPerp, frobInner_one_one]
  simp_rw [hrw]
  rw [integral_sub (hD.mul_const (frobInner Y H)) hint, integral_mul_const, hprod, hDmean]
  change (1 - (2*(m : ℝ) + frobInner 1 (projS (unitRows w) 1))/((d : ℝ)*(d+2))) *
      frobInner Y H - (2 + Y.trace) * frobInner Y H / ((d : ℝ)*(d+2)) = _
  rw [show frobInner 1 (projS (unitRows w) 1) = d - Y.trace by linarith only [htrace]]
  ring

/-- For each fixed base sample, the squared Schur distance is Lipschitz on
the sphere, with constant at most `√2` for Euclidean chordal distance. -/
theorem row_distance_spherical_variation (w : Fin m → Fin d → ℝ) {g h : Fin d → ℝ}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    (rowDistanceToSampleSq w g - rowDistanceToSampleSq w h)^2 ≤
      2 * ((unitDir g - unitDir h) ⬝ᵥ (unitDir g - unitDir h)) := by
  let u := unitDir g
  let v := unitDir h
  have hu : u ⬝ᵥ u = 1 := unitDir_dot_self_of_ne_zero hg
  have hv : v ⬝ᵥ v = 1 := unitDir_dot_self_of_ne_zero hh
  have feature (a b : Fin d → ℝ) : inner ℝ (fullRowFeature a) (fullRowFeature b) = (a ⬝ᵥ b)^2 := by
    let t : Fin 2 → Fin d → ℝ := ![a,b]
    have ht := congrFun (congrFun (gram_fullRowFeature t) 0) 1
    change inner ℝ (fullRowFeature a) (fullRowFeature b) = (a ⬝ᵥ b)^2 at ht
    exact ht
  have norm_feature {a : Fin d → ℝ} (ha : a ⬝ᵥ a = 1) : ‖fullRowFeature a‖ = 1 := by
    have he := feature a a
    rw [real_inner_self_eq_norm_sq, ha, one_pow] at he
    nlinarith only [he, norm_nonneg (fullRowFeature a)]
  by_cases hw : IsUnit (gramMatrix (unitRows w)).det
  · let S := fullFeatureSpan (unitRows w)
    have hs := projected_norm_sq_variation Sᗮ (fullRowFeature u) (fullRowFeature v)
      (norm_feature hu) (norm_feature hv)
    rw [feature] at hs
    rw [rowDistanceToSampleSq_eq_geometric w g hw, rowDistanceToSampleSq_eq_geometric w h hw,
      ← Submodule.starProjection_orthogonal_val, ← Submodule.starProjection_orthogonal_val]
    apply hs.trans
    change 1 - ((u ⬝ᵥ v)^2)^2 ≤ 2 * ((u-v) ⬝ᵥ (u-v))
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hu, hv, dotProduct_comm v u]
    nlinarith only [mul_nonneg (sq_nonneg ((u ⬝ᵥ v)-1)) (show 0 ≤ ((u ⬝ᵥ v)+1)^2+2 by positivity)]
  · simp only [rowDistanceToSampleSq, if_neg hw, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (by simpa using dotProduct_star_self_nonneg (u-v))

/-- A finite geometric expansion for a change of projection pairing, with
the exact signed remainder. The receiver can depend on the inserted row. -/
theorem finite_schur_expansion {d n : ℕ} (w : Fin n → Fin d → ℝ)
    (hw : IsUnit (gramMatrix (unitRows w)).det) (g : Fin d → ℝ) (H : Mat d) (J : ℕ) :
    let x := unitDir g
    let Y := projPerp (unitRows w) (1 : Mat d)
    let D := rowDistanceToSampleSq w g
    let z := frobInner (projPerp (Fin.cons x (unitRows w)) 1) H - frobInner Y H
    let q := (x ⬝ᵥ (Y *ᵥ x)) * (x ⬝ᵥ (projPerp (unitRows w) H *ᵥ x))
    z + q*(∑ k ∈ Finset.range J,(1-D)^k) = (1-D)^J*z := by
  intro x Y D z q
  have h := distance_mul_inserted_pairing (unitRows w) hw x H
  have hid : D*z = -q := by
    let R := projPerp (unitRows w) (vecMulVec x x)
    have heD : D = frobInner R R := by simp only [D,R,x,rowDistanceToSampleSq,ite_eq_left hw]
    change frobInner R R * frobInner (projPerp (Fin.cons x (unitRows w)) 1) H =
      frobInner R R * frobInner Y H - q at h
    rw [heD]
    dsimp only [z]
    rw [mul_sub]
    linarith only [h]
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ,mul_add,← add_assoc,ih,pow_succ]
    linear_combination ((1-D)^J)*hid

/-- On the lower Schur-distance event, each term retained in the preceding
expansion gains a fixed factor in the error for an arbitrary receiver. -/
theorem finite_schur_expansion_error {d n : ℕ} (w : Fin n → Fin d → ℝ)
    (hw : IsUnit (gramMatrix (unitRows w)).det) (g : Fin d → ℝ)
    (hD : 1/6 ≤ rowDistanceToSampleSq w g) (H : Mat d) (J : ℕ) :
    let x := unitDir g
    let Y := projPerp (unitRows w) (1 : Mat d)
    let D := rowDistanceToSampleSq w g
    let z := frobInner (projPerp (Fin.cons x (unitRows w)) 1) H - frobInner Y H
    let q := (x ⬝ᵥ (Y *ᵥ x)) * (x ⬝ᵥ (projPerp (unitRows w) H *ᵥ x))
    |z + q*(∑ k ∈ Finset.range J,(1-D)^k)| ≤ (5/6:ℝ)^J*|z| := by
  intro x Y D z q
  have hid : z + q*(∑ k ∈ Finset.range J,(1-D)^k) = (1-D)^J*z :=
    finite_schur_expansion w hw g H J
  have h0 : 0 ≤ 1-D := sub_nonneg.mpr (rowDistanceToSampleSq_le_one w g)
  have hi : 1-D ≤ 5/6 := by dsimp only [D]; linarith
  rw [hid, abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hi _) (abs_nonneg _)

end EllipsoidFitting.Roadmap.VerticalPolynomial

end

/-! ## `critical_vertical_angular_reference` -/

section

/-! Angular-pairing moments when the symmetric test matrix is frozen. -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical

namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne CompressedLiftGram ProjectedIdentityRotation

open private diagonalization from roadmap.critical_fresh_diagonal
open private u12_frobInner_diagonal_left from proof.tracefree_polar

/-- A deterministic symmetric test of Frobenius energy `d` has dimension-uniform
even moments against the truncated trace-free projected identity. -/
theorem frozen_projection_moment {d m : ℕ} (hd : 0 < d) (X : Mat d) (hx : X.IsSymm) (q : ℕ) :
    (∫ v : Fin m → Fin d → ℝ, (frobInner (truncatedTraceFreeIdentity v) X)^(2*q)
      ∂gaussianSample d m) ≤ (((256*(q:ℝ))^2/(d:ℝ))*frobInner X X)^q := by
  obtain ⟨U,b,he,heb⟩ := diagonalization 2 X hx
  have hmass : ∑ i, (b i)^2 = frobInner X X := by
    rw [←heb, frobInner, hx.eq, pow_two]
  let F := fun v : Fin m → Fin d → ℝ => truncatedTraceFreeIdentity v
  have hrot (v : Fin m → Fin d → ℝ) :
      frobInner (F v) X = frobInner (diagonal b) (F (rotateSample U v)) := by
    rw [←frobInner_conjugate U, frobInner_comm (conjugate U (F v)) _, he]
    rw [show F (rotateSample U v) = _ from truncatedTraceFreeIdentity_rotate U v]
  calc
    _ = ∫ v : Fin m → Fin d → ℝ, (frobInner (diagonal b) (F v))^(2*q) ∂gaussianSample d m := by
      simp_rw [show ∀ v, frobInner (truncatedTraceFreeIdentity v) X =
        frobInner (diagonal b) (F (rotateSample U v)) from hrot]
      exact integral_rotateSample U (fun v => (frobInner (diagonal b) (F v))^(2*q))
    _ ≤ ∫ v : Fin m → Fin d → ℝ, (frobInner X X)^q*(truncatedIdentityDiagonalEnergy v)^q
        ∂gaussianSample d m := by
      apply integral_mono_of_nonneg (.of_forall fun _ => (even_two.mul_right q).pow_nonneg _)
        ((integrable_truncatedIdentityDiagonalEnergy_pow q).const_mul _) (.of_forall fun v => ?_)
      dsimp only
      rw [pow_mul, ←mul_pow, u12_frobInner_diagonal_left]
      apply pow_le_pow_left₀ (sq_nonneg _) _ _
      rw [←hmass]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun i => F v i i)
    _ ≤ _ := by
      rw [integral_const_mul,mul_pow,mul_comm]
      exact mul_le_mul_of_nonneg_right (integral_truncatedIdentityDiagonalEnergy_pow_le hd q)
        (pow_nonneg (frobInner_self_nonneg X) q)

/-- For an independent test sample generating the retained nonlinear matrix,
the angular projection pairing has uniformly bounded second moment. -/
theorem independent_source_projection_second_moment {ε : ℝ} {m : ℕ → ℕ} (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1) :
    ∀ᶠ d : ℕ in atTop,
      (∫ w : Fin (m d) → Fin d → ℝ, ∫ v : Fin (m d) → Fin d → ℝ,
        (frobInner (truncatedTraceFreeIdentity v) (evaluateFramed w (source ε c S d)))^2
        ∂gaussianSample d (m d) ∂gaussianSample d (m d)) ≤ 2097152 := by
  filter_upwards [hc,hv,eventually_gt_atTop (0:ℕ)] with d hc hv hd
  let H := source ε c S d
  let E := fun v : Fin (m d) → Fin d → ℝ => frobInner (evaluateFramed v H) (evaluateFramed v H)
  have hi : Integrable E (gaussianSample d (m d)) := by
    simp only [E, frobInner_eq_sum, ←sq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((evaluateFramed_isPolyFn H i j).pow 2).integrable
  have hp : ∀ t ∈ (retainedWith ε c S d).support, Cactus.Proper t := retained_support_proper _ _ _ _ hc
  have hH : H ∈ horizontalSpace := properHorizontalPolynomial_mem_horizontalSpace _ _ _ hp
  unfold retainedWith at hv
  rw [retained_leadingVariance_eq _ _ _ _ hc] at hv
  have hmean : ∫ v, E v ∂gaussianSample d (m d) ≤ 32*d :=
    near_source_energy hd (by unfold aspect; positivity) (by unfold aspect; apply le_of_eq; ring) _ hp hv
  calc
    _ ≤ ∫ w, (65536/(d:ℝ))*E w ∂gaussianSample d (m d) := by
      apply integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
        (hi.const_mul _) (.of_forall fun w => ?_)
      simpa only [Nat.mul_one,Nat.cast_one,mul_one,pow_one, show (256:ℝ)^2=65536 by norm_num] using
        frozen_projection_moment (m:=m d) hd (evaluateFramed w H)
          (VerticalMPCollision.evaluateFramed_horizontalSpace_isSymm w H hH) 1
    _ ≤ _ := by
      rw [integral_const_mul]
      apply (mul_le_mul_of_nonneg_left hmean (by positivity : 0 ≤ 65536/(d:ℝ))).trans_eq
      field_simp
      ring

end EllipsoidFitting.Roadmap.VerticalPolynomial

end

/-! ## `critical_vertical_split` -/

section

/-! # Splitting the vertical moment hypothesis

`vertical_estimate_of_clipped_trace` needs one clipped even-trace bound for
`polynomialResidual = verticalMain + verticalCenter`. By Minkowski's inequality for even trace powers
(`trace_pow_add_le`), it suffices to bound the clipped traces of the two summands separately:
the base-matrix term (a random scalar times the trace-free part of `baseMatrix`) and the centered
angular path term. The second is the `clippedPath` moment of `angular_path_moment.lean`. -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse CompressedLiftGram ProjectedIdentityFeedback
  CompressedLiftGram.PolynomialDiagonal AngularProjection

open private response_subtraction from roadmap.angular
open private near_trial_gates source_energy_good_at from roadmap.critical_window_construction
open private sub_poly sampleNorm_poly traceFreeGram_poly centeredPath_poly from roadmap.angular
open EllipsoidFitting.Roadmap.AngularProjection (centeredPath_isSymm)
open private near_source_rows from roadmap.critical_window_construction

variable {d m : ℕ}

/-- The base-matrix part of `polynomialResidual`. -/
noncomputable def verticalMain (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) : Mat d :=
  polynomialScale v γ (mpLongInverseCap 1280 d 0) • verticalTraceFreePart (baseMatrix v γ H)

/-- The centered-path part of `polynomialResidual`. -/
noncomputable def verticalCenter (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) : Mat d :=
  (meanCoefficient v γ H / (d : ℝ)) • centeredPath v γ (mpLongInverseCap 1280 d 0)

theorem polynomialResidual_eq_add (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) :
    polynomialResidual v γ H = verticalMain v γ H + verticalCenter v γ H := rfl

theorem verticalMain_poly (hd : 0 < d) (γ : ℝ) (H : FramedCombination) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => verticalMain v γ H i j) := by
  have hB : IsPolyFn (fun v : Fin m → Fin d → ℝ => verticalTraceFreePart (baseMatrix v γ H) i j) := by
    simp only [verticalTraceFreePart,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.trace,Matrix.diag,div_eq_mul_inv]
    exact sub_poly (baseMatrix_poly γ H i j) (((IsPolyFn.sum _ fun k _ => baseMatrix_poly γ H k k).mul
      (IsPolyFn.const _)).mul (IsPolyFn.const _))
  simp only [verticalMain, Matrix.smul_apply, smul_eq_mul]
  exact (polynomialScale_poly hd γ _).mul hB

theorem verticalCenter_poly (hd : 0 < d) (γ : ℝ) (H : FramedCombination) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => verticalCenter v γ H i j) := by
  simp only [verticalCenter, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
  exact ((meanCoefficient_poly γ H).mul (IsPolyFn.const _)).mul (centeredPath_poly hd γ _ i j)

/-- Clipping commutes with Minkowski up to the factor `2^(2p-1)`. -/
theorem clipped_trace_add_le {A B : Mat d} (hA : A.IsSymm) (hB : B.IsSymm) {p : ℕ} (hp : 0 < p)
    {R : ℝ} (hR : 0 ≤ R) :
    min (((A + B) ^ (2 * p)).trace) (R ^ (2 * p)) ≤
      2 ^ (2 * p - 1) * (min ((A ^ (2 * p)).trace) (R ^ (2 * p)) +
        min ((B ^ (2 * p)).trace) (R ^ (2 * p))) := by
  have hev : Even (2 * p) := even_two_mul p
  have ha := trace_even_pow_nonneg hA hev
  have hb := trace_even_pow_nonneg hB hev
  have hM := trace_pow_add_le hA hB hev (by omega)
  have hRp : 0 ≤ R ^ (2 * p) := pow_nonneg hR _
  have h1 : (1 : ℝ) ≤ 2 ^ (2 * p - 1) := one_le_pow₀ (by norm_num)
  have hma : 0 ≤ min ((A ^ (2 * p)).trace) (R ^ (2 * p)) := le_min ha hRp
  have hmb : 0 ≤ min ((B ^ (2 * p)).trace) (R ^ (2 * p)) := le_min hb hRp
  by_cases hca : R ^ (2 * p) ≤ (A ^ (2 * p)).trace
  · rw [min_eq_right hca]
    calc _ ≤ R ^ (2 * p) := min_le_right _ _
      _ ≤ 2 ^ (2 * p - 1) * R ^ (2 * p) := le_mul_of_one_le_left hRp h1
      _ ≤ _ := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (2 * p - 1)) hmb]
  · by_cases hcb : R ^ (2 * p) ≤ (B ^ (2 * p)).trace
    · rw [min_eq_right hcb]
      calc _ ≤ R ^ (2 * p) := min_le_right _ _
        _ ≤ 2 ^ (2 * p - 1) * R ^ (2 * p) := le_mul_of_one_le_left hRp h1
        _ ≤ _ := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (2 * p - 1)) hma]
    · rw [min_eq_left (not_le.mp hca).le, min_eq_left (not_le.mp hcb).le]
      exact (min_le_left _ _).trans hM

/-- A clipped even trace of a symmetric polynomial matrix is integrable. -/
theorem integrable_clipped_trace (X : (Fin m → Fin d → ℝ) → Mat d)
    (hpoly : ∀ i j, IsPolyFn (fun v => X v i j)) (hs : ∀ v, (X v).IsSymm) {p : ℕ} (R : ℝ) :
    Integrable (fun v => min (((X v) ^ (2 * p)).trace) (R ^ (2 * p))) (gaussianSample d m) := by
  have hi : Integrable (fun v => ((X v) ^ (2 * p)).trace) (gaussianSample d m) :=
    (IsPolyFn.trace_pow hpoly (2 * p)).integrable
  apply hi.mono' (hi.aestronglyMeasurable.inf aestronglyMeasurable_const)
  refine Eventually.of_forall fun v => ?_
  have h0 := trace_even_pow_nonneg (hs v) (even_two_mul p)
  show ‖min (((X v) ^ (2 * p)).trace) (R ^ (2 * p))‖ ≤ ((X v) ^ (2 * p)).trace
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min h0 ((even_two_mul p).pow_nonneg R))]
  exact min_le_left _ _

theorem two_pow_split (p : ℕ) (hp : 0 < p) (b : ℝ) :
    (2 : ℝ) ^ (2 * p - 1) * (1 / 2 ^ (2 * p) * b + 1 / 2 ^ (2 * p) * b) = b := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * p = k + 1 := ⟨2 * p - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, pow_succ]
  field_simp
  ring

/-- **The Minkowski split.** The single clipped-trace hypothesis of
`vertical_estimate_of_clipped_trace` follows from two separate ones, for the base-matrix term and
for the centered-path term of `polynomialResidual`, each with the target bound divided by `2^(2p)`.

Paper: not in the paper (roadmap reduction); Minkowski for even trace powers is
`trace_pow_add_le`. -/
theorem vertical_estimate_of_split_traces {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (m : ℕ → ℕ) (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (c : ℕ → ℕ → ℝ) (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0) (S : ℕ → ℕ) (C : ℝ)
    (hS : ∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ))
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    {p : ℕ} (hp : 0 < p) (hpε : 1 < (ε/4)*(2*p:ℕ))
    (hmain : ∀ᶠ d : ℕ in atTop,
      (∫ v : Fin (m d) → Fin d → ℝ, min
        (((verticalMain v (aspect d (m d)) (source ε c S d))^(2*p)).trace)
        ((seedRate ε d)^(2*p)) ∂gaussianSample d (m d)) ≤
          1 / 2 ^ (2 * p) * ((d:ℝ)*((d:ℝ)^(-1/2+ε/4))^(2*p)))
    (hcenter : ∀ᶠ d : ℕ in atTop,
      (∫ v : Fin (m d) → Fin d → ℝ, min
        (((verticalCenter v (aspect d (m d)) (source ε c S d))^(2*p)).trace)
        ((seedRate ε d)^(2*p)) ∂gaussianSample d (m d)) ≤
          1 / 2 ^ (2 * p) * ((d:ℝ)*((d:ℝ)^(-1/2+ε/4))^(2*p))) :
    Nonempty (VerticalEstimate ε m c S) := by
  apply vertical_estimate_of_clipped_trace hε hu m ha c hc S C hS hv hp hpε
  filter_upwards [hmain, hcenter, hc, eventually_ge_atTop (1:ℕ),
    near_source_rows hε hu S C hS c (ha.aspect_range.mono fun _ h => h.1)] with d hA hB h1 hd hrows
  let γ := aspect d (m d)
  let H := source ε c S d
  let R := seedRate ε d
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hR : 0 ≤ R := (Real.rpow_pos_of_pos hd0 _).le
  have hH : H ∈ horizontalSpace :=
    properHorizontalPolynomial_mem_horizontalSpace _ _ _ (retained_support_proper _ _ _ _ h1)
  have hX (v : Fin (m d) → Fin d → ℝ) : (polynomialResidual v γ H).IsSymm :=
    polynomialResidual_isSymm v γ H hH (by dsimp [γ,aspect]; ring) hrows
  have hBs (v : Fin (m d) → Fin d → ℝ) : (verticalCenter v γ H).IsSymm :=
    (centeredPath_isSymm v γ _).smul _
  have hAs (v : Fin (m d) → Fin d → ℝ) : (verticalMain v γ H).IsSymm := by
    have : verticalMain v γ H = polynomialResidual v γ H - verticalCenter v γ H := by
      rw [polynomialResidual_eq_add]; abel
    rw [this]; exact (hX v).sub (hBs v)
  have iA := integrable_clipped_trace (p := p) (fun v : Fin (m d) → Fin d → ℝ => verticalMain v γ H)
    (verticalMain_poly hd γ H) hAs R
  have iB := integrable_clipped_trace (p := p) (fun v : Fin (m d) → Fin d → ℝ => verticalCenter v γ H)
    (verticalCenter_poly hd γ H) hBs R
  have iX := integrable_clipped_trace (p := p) (fun v : Fin (m d) → Fin d → ℝ => polynomialResidual v γ H)
    (polynomialResidual_poly hd γ H) hX R
  have hmono : ∫ v : Fin (m d) → Fin d → ℝ, min (((polynomialResidual v γ H) ^ (2 * p)).trace) (R ^ (2 * p))
        ∂gaussianSample d (m d) ≤
      ∫ v : Fin (m d) → Fin d → ℝ, 2 ^ (2 * p - 1) *
        (min (((verticalMain v γ H) ^ (2 * p)).trace) (R ^ (2 * p)) +
          min (((verticalCenter v γ H) ^ (2 * p)).trace) (R ^ (2 * p))) ∂gaussianSample d (m d) :=
    integral_mono iX ((iA.add iB).const_mul _) fun v => by
      rw [polynomialResidual_eq_add]
      exact clipped_trace_add_le (hAs v) (hBs v) hp hR
  rw [integral_const_mul, integral_add iA iB] at hmono
  refine hmono.trans ?_
  have hb := add_le_add hA hB
  calc _ ≤ (2 : ℝ) ^ (2 * p - 1) * (1 / 2 ^ (2 * p) * ((d:ℝ)*((d:ℝ)^(-1/2+ε/4))^(2*p)) +
        1 / 2 ^ (2 * p) * ((d:ℝ)*((d:ℝ)^(-1/2+ε/4))^(2*p))) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := two_pow_split p hp _

end EllipsoidFitting.Roadmap.VerticalPolynomial

end

/-! ## `critical_vertical_tasks` -/

section

/-! Independent matrix and scalar estimates for the critical vertical error.
The scalar keeps the signed pairing of the source and the collision base. -/

open Filter Topology MeasureTheory Matrix Polynomial Asymptotics
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace EllipsoidFitting.Roadmap.VerticalPolynomial

open EllipsoidFitting.Graph Quantitative ProperRecursion OriginalEstimatesProof RemainingScaffold
  Quantitative.polynomialWitness GramRankOne MPInverse CompressedLiftGram ProjectedIdentityFeedback
  CompressedLiftGram.PolynomialDiagonal NonrootSourceSurrogate AngularProjection ProjectedIdentityRotation
  HorizontalMPEvolution VerticalLongFiniteCoefficients MPForcedRecurrence

open private near_trial_gates from roadmap.critical_window_construction
open private tf_smul from roadmap.critical_vertical_polynomial

variable {d m : ℕ}

/-- Splitting any same-sample reference matrix off the source pairing gives
one operator remainder and one scalar. -/
theorem split_identity_line (v : Fin m → Fin d → ℝ) (s : ℝ) (B X T : Mat d) :
    let Y := projPerp v (1:Mat d)
    verticalTraceFreePart (B+s • identityLineProjection v X) =
      verticalTraceFreePart (B-identityLineProjection v T) +
      (frobInner Y (T+s • X)/Y.trace) • verticalTraceFreePart Y := by
  intro Y
  have hlin : frobInner Y (T+s • X) = frobInner Y T + s*frobInner Y X := by
    rw [frobInner_add_right, frobInner_comm Y (s • X), frobInner_smul_left,frobInner_comm X Y]
  have hadd (U V : Mat d) : verticalTraceFreePart (U+V) = verticalTraceFreePart U+verticalTraceFreePart V := by
    simp only [verticalTraceFreePart,Matrix.trace_add,add_div,add_smul]
    abel
  rw [hlin, add_div,mul_div_assoc,add_smul,←tf_smul,←tf_smul,←smul_smul,
    show (frobInner Y T/Y.trace) • Y = identityLineProjection v T from rfl,
    show (frobInner Y X/Y.trace) • Y = identityLineProjection v X from rfl,
    verticalTraceFreePart_sub,hadd]
  abel

private theorem inverse_trace_le (hd : 1 ≤ d) (hm : m ≤ d^2) (v : Fin m → Fin d → ℝ)
    {γ : ℝ} (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4) (hg : feedbackWindow γ v) (hh : ‖H2Covariance.h2Gram v‖ ≤ 2) :
    |(projPerp v (1:Mat d)).trace|⁻¹ ≤ 601 := by
  have hT := (traceFreeGram_inverse_of_offdiag_window (by omega) v hl hu hg).1
  have hF := zero_lt_one.trans_le (identityFeedbackScale_ge_one (by omega) v)
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [trace_projectedIdentity (by omega) v hT,abs_of_pos (mul_pos (inv_pos.mpr hF) hd0),
    _root_.mul_inv_rev,inv_inv,mul_comm,←div_eq_mul_inv,div_le_iff₀ hd0]
  exact identityFeedbackScale_le_of_window_h2 hd hm v hl hu hg hh

/-- The reference may depend on all rows. Only its pairing with the signed
source correction is tested, allowing cancellation between the two matrices. -/
theorem vertical_estimate_of_reference_and_pairing_at_power {ε β : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hgap : β < ε)
    (m : ℕ → ℕ) (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (c : ℕ → ℕ → ℝ) (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0) (S : ℕ → ℕ) (C : ℝ)
    (hS : ∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ))
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    (T : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Mat d)
    {r : ℕ → ℝ} (hr : r =o[atTop] inverseDegreeCube (degree ε))
    (hmat : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (verticalTraceFreePart (baseMatrix v (aspect d (m d)) (source ε c S d) -
        identityLineProjection v (T d v))) (r d)))
    {M : ℝ} (hM : 0 ≤ M)
    (hpair : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      |frobInner (projPerp v (1:Mat d)) (T d v+(1-γ)⁻¹ • evaluateFramed v (source ε c S d))| ≤
        M*(d:ℝ)^β)) :
    Nonempty (VerticalEstimate ε m c S) := by
  let L : ℝ := 601 * (2*270336) * M
  let δ := (ε-β)/2
  let w := fun d : ℕ => (d:ℝ)^(-(1/2)+β+δ)
  have hw : w =o[atTop] inverseDegreeCube (degree ε) := by
    apply IsLittleO.trans_isBigO _ (slack_theta hε hu).symm.isBigO
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd hzero
      exact absurd hzero (Real.rpow_pos_of_pos (by exact_mod_cast hd) _).ne'
    · have hlim := (tendsto_rpow_neg_atTop (show 0 < δ by dsimp [δ]; linarith)).comp
          (tendsto_natCast_atTop_atTop (R:=ℝ))
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
      have hd0 : (0:ℝ) < d := by exact_mod_cast hd
      change (d:ℝ)^(-δ) = (d:ℝ)^(-(1/2)+β+δ)/(d:ℝ)^(-(1/2-ε))
      rw [←Real.rpow_sub hd0]
      congr 1
      dsimp [δ]; ring
  apply vertical_estimate_of_identity_line hε hu m ha c hc S C hS hv (hr.add (hw.const_mul_left L))
  apply (((hmat.and hpair).and (angular_projection_rate ha (show 0 < δ by dsimp [δ]; linarith))).and (near_trial_gates ha)).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,eventually_ge_atTop (1:ℕ)] with d hg hm hd v h
  let Y := projPerp v (1:Mat d)
  let s := (1-aspect d (m d))⁻¹
  let X := evaluateFramed v (source ε c S d)
  let a := frobInner Y (T d v+s • X)
  obtain ⟨⟨⟨hb,hp⟩,hy⟩,hgate⟩ := h
  change |a| ≤ M*(d:ℝ)^β at hp
  have hi := inverse_trace_le hd hm.2.1 v hg.1 hg.2 hgate.1 hgate.2.1
  have hcoef : |a/Y.trace| ≤ M*(d:ℝ)^β*601 := by
    rw [abs_div,div_eq_mul_inv]
    exact mul_le_mul hp hi (inv_nonneg.mpr (abs_nonneg _)) (by positivity)
  have hline := (verticalTraceFreePart_qf hd hy).smul (a/Y.trace)
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hline' : QFBound ((a/Y.trace) • verticalTraceFreePart Y) (L*w d) := by
    apply hline.mono ((mul_le_mul_of_nonneg_right hcoef (by positivity)).trans_eq ?_)
    rw [show M*(d:ℝ)^β*601*(2*(270336*(d:ℝ)^(-(1/2)+δ))) =
      L*((d:ℝ)^β*(d:ℝ)^(-(1/2)+δ)) by dsimp only [L]; ring,←Real.rpow_add hd0]
    dsimp only [w]; congr 2; ring
  dsimp only
  rw [split_identity_line v _ _ _ (T d v)]
  exact hb.add hline'

/-- The original quarter-of-epsilon pairing budget. -/
theorem vertical_estimate_of_reference_and_pairing {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (m : ℕ → ℕ) (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (c : ℕ → ℕ → ℝ) (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0) (S : ℕ → ℕ) (C : ℝ)
    (hS : ∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ))
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    (T : (d : ℕ) → (Fin (m d) → Fin d → ℝ) → Mat d)
    {r : ℕ → ℝ} (hr : r =o[atTop] inverseDegreeCube (degree ε))
    (hmat : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      QFBound (verticalTraceFreePart (baseMatrix v (aspect d (m d)) (source ε c S d) -
        identityLineProjection v (T d v))) (r d)))
    {M : ℝ} (hM : 0 ≤ M)
    (hpair : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      |frobInner (projPerp v (1:Mat d)) (T d v+(1-γ)⁻¹ • evaluateFramed v (source ε c S d))| ≤
        M*(d:ℝ)^(ε/4))) :
    Nonempty (VerticalEstimate ε m c S) :=
  vertical_estimate_of_reference_and_pairing_at_power hε hu (by linarith : ε/4 < ε)
    m ha c hc S C hS hv T hr hmat hM hpair

/-- The matrix job estimates the trace-free part of the base after subtracting
its Frobenius projection onto the projected identity. The scalar job tests the
base and source together, to the looser tolerance `M d^(ε/4)`. -/
theorem vertical_estimate_of_transverse_base_and_pairing {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (m : ℕ → ℕ) (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d)))
    (c : ℕ → ℕ → ℝ) (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0) (S : ℕ → ℕ) (C : ℝ)
    (hS : ∀ d, (S d : ℝ) ≤ C * (degree ε d : ℝ))
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    {r : ℕ → ℝ} (hr : r =o[atTop] inverseDegreeCube (degree ε))
    (hmat : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let B := baseMatrix v (aspect d (m d)) (source ε c S d)
      QFBound (verticalTraceFreePart (B-identityLineProjection v B)) (r d)))
    {M : ℝ} (hM : 0 ≤ M)
    (hpair : GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := source ε c S d
      |frobInner (projPerp v (1:Mat d)) (baseMatrix v γ H+(1-γ)⁻¹ • evaluateFramed v H)| ≤ M*(d:ℝ)^(ε/4))) :
    Nonempty (VerticalEstimate ε m c S) :=
  vertical_estimate_of_reference_and_pairing hε hu m ha c hc S C hS hv
    (fun d v => baseMatrix v (aspect d (m d)) (source ε c S d)) hr hmat hM hpair

/-- The signed collision convolution before the diagonal trial is added. -/
noncomputable def collisionConvolution (v : Fin m → Fin d → ℝ) (γ : ℝ) (H : FramedCombination) : Mat d :=
  rawPrimitiveConvolution v γ
    (forcingPrimitive (-horizontalPositiveInitialCollision H v) (collisionRemainderForcing H v))
    ⌈1280*Real.log (d:ℝ)⌉₊

open private u12_dot_tfDiag from proof.tracefree_polar
open private trial_sum from graph.polynomial.vertical.diagonal
open private trial_scalar_on_gates diagonal_energy_good_at source_energy_good_at from roadmap.critical_window_construction
open private inverse_gates from roadmap.critical_vertical_polynomial

private theorem schur_scalar_eq (hd : d ≠ 0) (v : Fin m → Fin d → ℝ) (hG : IsUnit (gramMatrix v).det)
    (γ : ℝ) (p : ℝ[X]) (w : Fin m → ℝ) :
    let Y := projPerp v (1:Mat d)
    let q := trialCoordinates v γ p w
    let t := trialWeights v γ p w
    let z := q+(traceFreeDiagonalCoordinates v)ᵀ *ᵥ t
    frobInner Y (offdiagLift v t-diagonal q) =
      -(z ⬝ᵥ traceFreeIdentityDiagonal v) - sourceScalar v t * Y.trace := by
  intro Y q t z
  have hzero : frobInner Y (liftMap v t) = 0 := by
    rw [frobInner_liftMap_right, constraintMap_projPerp v hG,zero_dotProduct]
  have ho : offdiagLift v t = liftMap v t - diagonalPart (liftMap v t) := by
    unfold diagonalPart
    rw [sub_sub_cancel]
    rfl
  have hmat : offdiagLift v t-diagonal q = liftMap v t - diagonal z - sourceScalar v t • (1:Mat d) := by
    rw [ho,diagonalPart_liftMap_eq_traceFree,traceFreeDiagonalLift_eq_diagonal_transpose]
    dsimp only [z]
    rw [show diagonal (q+(traceFreeDiagonalCoordinates v)ᵀ *ᵥ t) = diagonal q + diagonal ((traceFreeDiagonalCoordinates v)ᵀ *ᵥ t) from (Matrix.diagonal_add ..).symm]
    change _ = liftMap v t - _ - ((sampleNormVector v ⬝ᵥ t)/(d:ℝ)) • 1
    abel
  have hz : ∑ i,z i = 0 := by
    simp only [z,q,Pi.add_apply,Finset.sum_add_distrib,trial_sum hd v γ p w,
      sum_traceFreeDiagonalCoordinates_transpose_mulVec hd,zero_add]
  have hdot := u12_dot_tfDiag z hz Y
  have hdiag : tfDiag Y = traceFreeIdentityDiagonal v := by
    funext i
    simp [tfDiag,Y,traceFreeIdentityDiagonal,traceFreeIdentity]
  rw [hdiag,frobInner_comm (diagonal z) Y] at hdot
  rw [hmat,frobInner_sub_right,frobInner_sub_right,hzero,←hdot,
    frobInner_comm Y (_ • _),frobInner_smul_left,frobInner_one_left,zero_sub]

private theorem schur_scalar_on_gates {k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hm : m ≤ d^2)
    (hm0 : m ≠ 0) (v : Fin m → Fin d → ℝ) (H : FramedCombination)
    {γ : ℝ} (hl : 1/4 ≤ γ) (hu : γ ≤ 3/4) (hg : feedbackWindow γ v)
    (hh : ‖H2Covariance.h2Gram v‖ ≤ 2)
    (hD : ‖centeredPolynomialKernel v γ (verticalDiagonalPolynomial (d:=d) γ)‖ ≤ 1)
    (hW : WishartProjection.wishartStatistic v ≤ 4096)
    (hE : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ (d:ℝ)*(k:ℝ)^4)
    (hP : ‖(offdiagGram v)⁻¹-aeval (offdiagGram v) (verticalDiagonalPolynomial (d:=d) γ)‖ ≤ ((d:ℝ)⁻¹)^2)
    (hy : traceFreeIdentityDiagonal v ⬝ᵥ traceFreeIdentityDiagonal v ≤ (1024*(k:ℝ))^2/(d:ℝ)) :
    let Y := projPerp v (1:Mat d)
    |frobInner Y (baseMatrix v γ H-collisionConvolution v γ H)| ≤ 10^16*(k:ℝ)^3 := by
  intro Y
  let p := verticalDiagonalPolynomial (d:=d) γ
  let w := directSourceWeight H p v
  let q := trialCoordinates v γ p w
  let t := trialWeights v γ p w
  let U := (traceFreeDiagonalCoordinates v)ᵀ
  let u := U *ᵥ w
  let z := q + U *ᵥ t
  let D := centeredPolynomialKernel v γ p
  let y := traceFreeIdentityDiagonal v
  let R := Real.sqrt d*(k:ℝ)^2
  have hM := (gramMatrix_inverse_of_offdiag_window v hl hu hg).1
  have ht0 : 0 ≤ Y.trace := by rw [←t11_frob_projPerp_one v hM]; exact frobInner_self_nonneg _
  have ht : |Y.trace| ≤ 4096 := by
    rw [abs_of_nonneg ht0,←t11_frob_projPerp_one v hM]
    exact (WishartProjection.frob_projected_identity_le_wishartStatistic hm0 v hM).trans hW
  have hs := trial_scalar_on_gates hd hk hm v H hl hu hg hh hD hE hP hy
  have he : frobInner (evaluateFramed v H) (evaluateFramed v H) ≤ R^2 := by
    simpa only [R,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul] using hE
  have hu' : euclidean u ≤ 404*R :=
    (diagonal_trial_source_gates (by omega) v hl hu H hg hh hP (by dsimp only [R];positivity) he).2.2.1
  have hr : 0 ≤ 1-γ := by linarith
  have hr' : (1-γ)^2 ≤ 1 := pow_le_one₀ hr (by linarith)
  have hdu (b : Fin d → ℝ) : euclidean (D *ᵥ b) ≤ euclidean b :=
    (euclidean_mulVec D b).trans ((mul_le_mul_of_nonneg_right hD (euclidean_nonneg _)).trans_eq (one_mul _))
  have hz : z = u-(1-γ)^2 • (D *ᵥ (D *ᵥ u)) := by
    have eq := trial_coordinate_equation (by omega) v γ (by linarith) p w
    change u - q - U *ᵥ t = (1-γ)^2 • (D *ᵥ (D *ᵥ u)) at eq
    dsimp only [z]
    rw [←eq]
    abel
  have hzn : euclidean z ≤ 808*R := by
    rw [hz]
    apply (euclidean_sub ..).trans
    rw [euclidean_smul,abs_of_nonneg (sq_nonneg _)]
    have hprod := mul_le_mul hr' ((hdu _).trans (hdu u)) (euclidean_nonneg _) zero_le_one
    linarith only [hprod,hu']
  have hres : |z ⬝ᵥ y| ≤ (808*1024)*(k:ℝ)^3 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    have hcs : (z ⬝ᵥ y)^2 ≤ (z ⬝ᵥ z)*(y ⬝ᵥ y) := by
      simpa only [dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z y
    have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    rw [←euclidean_sq] at hcs
    apply hcs.trans ((mul_le_mul (pow_le_pow_left₀ (euclidean_nonneg _) hzn 2) hy
      (by rw [←euclidean_sq];positivity) (sq_nonneg _)).trans_eq ?_)
    simp only [R,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp
  have htotal := calc
    |-(z ⬝ᵥ y) - sourceScalar v t * Y.trace| ≤ |z ⬝ᵥ y| + |sourceScalar v t| * |Y.trace| := by
      simpa only [abs_neg,abs_mul] using abs_sub (-(z ⬝ᵥ y)) (sourceScalar v t * Y.trace)
    _ ≤ (808*1024)*(k:ℝ)^3+(((3*120801*1024+9)*808)*(k:ℝ)^3)*4096 :=
      add_le_add hres (mul_le_mul hs ht (abs_nonneg _) (by positivity))
  have hfac : |(1-γ)⁻¹| ≤ 4 := by
    have hrp : 0 < 1-γ := by linarith
    rw [abs_of_pos (inv_pos.mpr hrp),←one_div,div_le_iff₀ hrp]; linarith
  have hsub : baseMatrix v γ H-collisionConvolution v γ H = (1-γ)⁻¹ • (offdiagLift v t-diagonal q) := by
    dsimp only [baseMatrix,collisionConvolution,p,q,w,t]
    abel
  rw [hsub,frobInner_comm Y (_ • _),frobInner_smul_left,frobInner_comm _ Y,
    schur_scalar_eq (by omega) v hM γ p w, abs_mul]
  exact (mul_le_mul hfac htotal (abs_nonneg _) (by norm_num)).trans (by nlinarith only [pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) 3])

/-- The whole diagonal trial contributes a tight amount to the signed scalar
test, uniformly in retained degree. -/
theorem schur_pairing_good_at {ε : ℝ} {m : ℕ → ℕ}
    (ha : AdmissibleFamily 0 1 m (fun d => aspect d (m d))) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ)
    (hc : ∀ᶠ d : ℕ in atTop, c d 1 = 0)
    (hv : ∀ᶠ d : ℕ in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c S d) ≤ 1)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let γ := aspect d (m d)
      let H := source ε c S d
      |frobInner (projPerp v (1:Mat d)) (baseMatrix v γ H-collisionConvolution v γ H)| ≤ 10^16*(k d:ℝ)^3) := by
  apply ((((near_trial_gates ha).and (diagonal_energy_good_at k hk ha)).and
    (source_energy_good_at c S k hk hc hv)).and (inverse_gates ha)).mono
  filter_upwards [ha.aspect_range,feedback_dimensions ha,hk.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ),
    SourceSchurBudget.eventually_inverse_sub_two_norm_le_inverse_square 1280 (by norm_num)] with d hg hm hk1 hd hp v h
  exact schur_scalar_on_gates hd hk1 hm.2.1 hm.2.2.ne' v (source ε c S d) hg.1 hg.2 h.1.1.1.1
    h.1.1.1.2.1 h.1.1.1.2.2 h.2.2.1 h.1.2
    (by simpa only [verticalDiagonalPolynomial,mpLongInverseCap,Nat.zero_max] using hp (m d) 0 _ v hg.1 hg.2 h.1.1.1.1)
    (h.1.1.2 h.1.1.1.1)

/-- Operator task on the base orthogonal to the projected identity, followed
by trace subtraction. The required radius is little-o of the inverse degree cubed. -/
def TransverseBaseTask (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ r : ℕ → ℝ, r =o[atTop] inverseDegreeCube (degree ε) ∧
    GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
      let B := baseMatrix v (aspect d (m d)) (source ε c S d)
      QFBound (verticalTraceFreePart (B-identityLineProjection v B)) (r d))

/-- Scalar task. Keep the signed raw collision convolution together with the
evaluated nonlinear source. No Schur trial or polynomial inverse weight enters. -/
def ReferencePairingPower (β ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ GaussianSampleGood (fun d (v : Fin (m d) → Fin d → ℝ) =>
    let γ := aspect d (m d)
    let H := source ε c S d
    |frobInner (projPerp v (1:Mat d)) (collisionConvolution v γ H+(1-γ)⁻¹ • evaluateFramed v H)| ≤ M*(d:ℝ)^β)

/-- The original scalar task with exponent `ε/4`. -/
def ReferencePairingTask (ε : ℝ) (m : ℕ → ℕ) (c : ℕ → ℕ → ℝ) (S : ℕ → ℕ) : Prop :=
  ReferencePairingPower (ε/4) ε m c S

/-- The two independent handoff tasks supply the vertical certificate on
either calibrated schedule. -/
theorem vertical_of_tasks_at_power_all_slacks {ε β : ℝ} (hε : 0 < ε) (hu : ε < 1/2)
    (hβ : 0 < β) (hgap : β < ε)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c)
    (hbase : TransverseBaseTask ε m c (witness hε hu).size)
    (hpair : ReferencePairingPower β ε m c (witness hε hu).size) :
    Nonempty (VerticalEstimate ε m c (witness hε hu).size) := by
  let P := witness hε hu
  have hdata : AdmissibleFamily 0 1 m (fun d => aspect d (m d)) ∧ (∀ᶠ d in atTop, c d 1 = 0) ∧
      (∀ᶠ d in atTop, leadingVariance (aspect d (m d)) (retainedWith ε c P.size d) ≤ 1) := by
    rcases hmc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨P.endpointPrimalAdmissible, P.eventually_primal_coefficients.mono (fun _ h => h.1),
        P.eventually_primal_variance.mono (fun _ h => h.2)⟩
    · exact ⟨P.endpointDualAdmissible, P.eventually_dual_coefficients.mono (fun _ h => h.1),
        P.eventually_dual_variance.mono (fun _ h => h.2)⟩
  obtain ⟨r,hr,hm⟩ := hbase
  obtain ⟨M,hM,hp⟩ := hpair
  apply vertical_estimate_of_reference_and_pairing_at_power hε hu hgap m hdata.1 c hdata.2.1 P.size
    (witnessCutoff+1) (witness_size_le hε hu) hdata.2.2
    (fun d v => baseMatrix v (aspect d (m d)) (source ε c P.size d)) hr hm (M:=M+8*10^16) (by positivity)
  let k := fun d : ℕ => ⌈(d:ℝ)^(β/3)⌉₊
  have hk : Tendsto k atTop atTop := tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (by positivity : 0<β/3)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply (hp.and (schur_pairing_good_at hdata.1 c P.size hdata.2.1 hdata.2.2 k hk)).mono
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd v h
  let γ := aspect d (m d)
  let H := source ε c P.size d
  let B := baseMatrix v γ H
  let R := collisionConvolution v γ H
  let X := (1-γ)⁻¹ • evaluateFramed v H
  let Y := projPerp v (1:Mat d)
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hkr : (k d:ℝ) ≤ 2*(d:ℝ)^(β/3) := (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)).le.trans
    (by linarith [Real.one_le_rpow hd1 (show 0 ≤ β/3 by positivity)])
  have hpow : (k d:ℝ)^3 ≤ 8*(d:ℝ)^β := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hkr 3).trans_eq
    rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg _),show β/3*((3:ℕ):ℝ) = β by ring]
    ring
  change |frobInner Y (B+X)| ≤ _
  rw [show B+X = (R+X)+(B-R) by abel,frobInner_add_right]
  exact (abs_add_le ..).trans ((add_le_add h.1 (h.2.trans (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 10^16)))).trans_eq (by ring))

/-- Compatibility form on the quarter-slack range. -/
theorem vertical_of_tasks_at_power {ε β : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    (hβ : 0 < β) (hgap : β < ε)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c)
    (hbase : TransverseBaseTask ε m c (witness hε hu).size)
    (hpair : ReferencePairingPower β ε m c (witness hε hu).size) :
    Nonempty (VerticalEstimate ε m c (witness hε hu).size) := by
  clear hs
  exact vertical_of_tasks_at_power_all_slacks hε hu hβ hgap hmc hbase hpair

/-- The two independent handoff tasks supply the vertical certificate on
either calibrated schedule. -/
theorem vertical_of_tasks {ε : ℝ} (hε : 0 < ε) (hu : ε < 1/2) (hs : ε ≤ 1/4)
    {m : ℕ → ℕ} {c : ℕ → ℕ → ℝ} (hmc : IsCalibratedHorizontalFamily hε hu m c)
    (hbase : TransverseBaseTask ε m c (witness hε hu).size)
    (hpair : ReferencePairingTask ε m c (witness hε hu).size) :
    Nonempty (VerticalEstimate ε m c (witness hε hu).size) :=
  vertical_of_tasks_at_power hε hu hs (by positivity : 0 < ε/4) (by linarith) hmc hbase hpair

end EllipsoidFitting.Roadmap.VerticalPolynomial

end
