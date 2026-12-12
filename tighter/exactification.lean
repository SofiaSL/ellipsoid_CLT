import Mathlib
import definitions
import linalg.psd

/-!
# Deterministic exactification transfer

From a positive matrix with common measurements to an actual ellipsoid fit.

* `hasEllipsoidFit_of_commonLevel`: if `R ⪰ 0` and `vᵢᵀ R vᵢ = c > 0` for every `i`, then
  `c⁻¹ R` fits; `hasEllipsoidFit_iff_commonLevel` is the converse as well.
* The feature normalization `Wᵢ = (gᵢ gᵢᵀ − I) / √d` (`feature`) and
  `frobInner_feature : ⟨Wᵢ, R⟩ = (gᵢᵀ R gᵢ − Tr R) / √d`. Hence `⟨Wᵢ, R⟩ = t` for every `i` iff
  `gᵢᵀ R gᵢ = √d t + Tr R` for every `i` (`quad_eq_of_frobInner_feature`).
* The centered measurement map `A_Z(R) = P_{1⊥}(⟨Zᵢ, R⟩)ᵢ` (`centeredMap`), and
  `centerVec_eq_zero_iff`: a vector is killed by centering iff it is constant.
* `hasEllipsoidFit_of_centered_zero`: if `S ⪰ b I` with `b > 0`, `A_W(S) = 0` and every point is
  nonzero, then the points have a fit (the common value is positive because `S ⪰ b I`).
* `hasEllipsoidFit_of_exactified`: the exactifier step. If `R̂ ⪰ a I`, `Δ` is symmetric with
  `|xᵀ Δ x| ≤ e |x|²` (`QFBound Δ e`, i.e. `‖Δ‖_op ≤ e`), `e < a`, and `A_W Δ = −A_W R̂`, then
  `R̂ + Δ` yields a fit. No trace normalization of `R̂ + Δ` is claimed.

Operator-norm bounds are expressed through the repository predicate `QFBound` (symmetric with
`|xᵀ E x| ≤ r xᵀx`), which for a symmetric matrix is `‖E‖_op ≤ r`.
-/

open Matrix
open scoped BigOperators

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d m n : ℕ}

/-! ### Common level to fit -/

/-- A PSD matrix with a common positive quadratic value on all points gives a fit after
rescaling by the inverse of that value. -/
theorem hasEllipsoidFit_of_commonLevel {v : Fin m → Fin d → ℝ} {R : Mat d} (hR : R.PosSemidef)
    {c : ℝ} (hc : 0 < c) (hv : ∀ i, v i ⬝ᵥ (R *ᵥ v i) = c) : HasEllipsoidFit v :=
  ⟨c⁻¹ • R, hR.smul (inv_nonneg.mpr hc.le), fun i => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hv i, inv_mul_cancel₀ hc.ne']⟩

/-- Fitting is equivalent to the existence of a PSD matrix with a common positive level. -/
theorem hasEllipsoidFit_iff_commonLevel {v : Fin m → Fin d → ℝ} :
    HasEllipsoidFit v ↔
      ∃ R : Mat d, R.PosSemidef ∧ ∃ c : ℝ, 0 < c ∧ ∀ i, v i ⬝ᵥ (R *ᵥ v i) = c := by
  constructor
  · rintro ⟨Λ, hΛ, hv⟩
    exact ⟨Λ, hΛ, 1, one_pos, hv⟩
  · rintro ⟨R, hR, c, hc, hv⟩
    exact hasEllipsoidFit_of_commonLevel hR hc hv

/-! ### Feature normalization -/

/-- The normalized feature `W = (g gᵀ − I) / √d`. -/
noncomputable def feature (d : ℕ) (g : Fin d → ℝ) : Mat d :=
  (Real.sqrt d)⁻¹ • (vecMulVec g g - 1)

theorem frobInner_sub_left' (A B C : Mat d) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp [frobInner, Matrix.sub_mul, Matrix.trace_sub]

theorem frobInner_smul_right' (c : ℝ) (A B : Mat d) :
    frobInner A (c • B) = c * frobInner A B := by
  simp [frobInner, Matrix.trace_smul]

/-- `⟨g gᵀ, R⟩ = gᵀ R g`. -/
theorem frobInner_vecMulVec_self (g : Fin d → ℝ) (R : Mat d) :
    frobInner (vecMulVec g g) R = g ⬝ᵥ (R *ᵥ g) := by
  rw [frobInner_eq_sum]
  simp only [vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `⟨W, R⟩ = (gᵀ R g − Tr R) / √d`. -/
theorem frobInner_feature (g : Fin d → ℝ) (R : Mat d) :
    frobInner (feature d g) R = (Real.sqrt d)⁻¹ * (g ⬝ᵥ (R *ᵥ g) - R.trace) := by
  rw [feature, frobInner_smul_left, frobInner_sub_left', frobInner_vecMulVec_self,
    frobInner_one_left]

/-- For `d > 0`: `⟨W, R⟩ = t` iff `gᵀ R g = √d t + Tr R`. -/
theorem frobInner_feature_eq_iff (hd : 0 < d) (g : Fin d → ℝ) (R : Mat d) (t : ℝ) :
    frobInner (feature d g) R = t ↔ g ⬝ᵥ (R *ᵥ g) = Real.sqrt d * t + R.trace := by
  have hs : Real.sqrt d ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hd)
  rw [frobInner_feature]
  constructor
  · intro h; rw [← h]; field_simp; ring
  · intro h; rw [h]; field_simp; ring

theorem quad_eq_of_frobInner_feature (hd : 0 < d) {g : Fin d → ℝ} {R : Mat d} {t : ℝ}
    (h : frobInner (feature d g) R = t) : g ⬝ᵥ (R *ᵥ g) = Real.sqrt d * t + R.trace :=
  (frobInner_feature_eq_iff hd g R t).mp h

/-- A PSD `R` with constant feature measurements `⟨Wᵢ, R⟩ = t` and `√d t + Tr R > 0` yields a
fit. -/
theorem hasEllipsoidFit_of_feature_const (hd : 0 < d) {v : Fin m → Fin d → ℝ} {R : Mat d}
    (hR : R.PosSemidef) {t : ℝ} (ht : ∀ i, frobInner (feature d (v i)) R = t)
    (hpos : 0 < Real.sqrt d * t + R.trace) : HasEllipsoidFit v :=
  hasEllipsoidFit_of_commonLevel hR hpos fun i => quad_eq_of_frobInner_feature hd (ht i)

/-! ### Centered measurement map -/

/-- Centering `P_{1⊥} y = y − mean(y) 𝟙`. -/
noncomputable def centerMap (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y i := y i - (∑ j, y j) / n
  map_add' y z := by
    funext i
    simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
    ring
  map_smul' c y := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum, mul_div_assoc]
    ring

theorem centerMap_apply (y : Fin n → ℝ) (i : Fin n) :
    centerMap n y i = y i - (∑ j, y j) / n := rfl

/-- A vector is killed by centering iff it is constant. -/
theorem centerMap_eq_zero_iff (y : Fin n → ℝ) : centerMap n y = 0 ↔ ∃ t, ∀ i, y i = t := by
  constructor
  · intro h
    refine ⟨(∑ j, y j) / n, fun i => ?_⟩
    have := congrFun h i
    rw [centerMap_apply, Pi.zero_apply] at this
    linarith
  · rintro ⟨t, ht⟩
    funext i
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (fun h => by subst h; exact i.elim0)).ne'
    rw [centerMap_apply, Pi.zero_apply]
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

/-- The measurement map `R ↦ (⟨Zᵢ, R⟩)ᵢ`. -/
noncomputable def measureMap (Z : Fin n → Mat d) : Mat d →ₗ[ℝ] (Fin n → ℝ) where
  toFun R i := frobInner (Z i) R
  map_add' R S := by funext i; exact frobInner_add_right _ _ _
  map_smul' c R := by funext i; exact frobInner_smul_right' _ _ _

theorem measureMap_apply (Z : Fin n → Mat d) (R : Mat d) (i : Fin n) :
    measureMap Z R i = frobInner (Z i) R := rfl

/-- The centered measurement map `A_Z(R) = P_{1⊥}(⟨Zᵢ, R⟩)ᵢ`. -/
noncomputable def centeredMap (Z : Fin n → Mat d) : Mat d →ₗ[ℝ] (Fin n → ℝ) :=
  (centerMap n).comp (measureMap Z)

theorem centeredMap_eq_zero_iff (Z : Fin n → Mat d) (R : Mat d) :
    centeredMap Z R = 0 ↔ ∃ t, ∀ i, frobInner (Z i) R = t := by
  rw [centeredMap, LinearMap.comp_apply, centerMap_eq_zero_iff]
  rfl

/-- The feature family of a sample. -/
noncomputable def features (v : Fin m → Fin d → ℝ) : Fin m → Mat d := fun i => feature d (v i)

/-! ### Fits from centered-zero positive matrices -/

private lemma dot_self_pos' {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (dot_self_nonneg x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

/-- If `S ⪰ b I` with `b > 0`, `A_W(S) = 0` and all points are nonzero, there is a fit. The
common level is `vᵢᵀ S vᵢ ≥ b |vᵢ|² > 0`. -/
theorem hasEllipsoidFit_of_centered_zero (hd : 0 < d) {v : Fin m → Fin d → ℝ} {S : Mat d}
    {b : ℝ} (hS : LoewnerLB S b) (hb : 0 < b) (h0 : centeredMap (features v) S = 0)
    (hv : ∀ i, v i ≠ 0) : HasEllipsoidFit v := by
  obtain ⟨t, ht⟩ := (centeredMap_eq_zero_iff _ _).mp h0
  have hq : ∀ i, v i ⬝ᵥ (S *ᵥ v i) = Real.sqrt d * t + S.trace := fun i =>
    quad_eq_of_frobInner_feature hd (ht i)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, PosSemidef.zero, fun i => i.elim0⟩
  · let i₀ : Fin m := ⟨0, hm⟩
    have hpos : 0 < Real.sqrt d * t + S.trace := by
      rw [← hq i₀]
      exact lt_of_lt_of_le (mul_pos hb (dot_self_pos' (hv i₀))) (hS.2 _)
    exact hasEllipsoidFit_of_commonLevel (hS.posSemidef hb.le) hpos hq

/-- The exactifier step. If `R̂ ⪰ a I`, `‖Δ‖_op ≤ e < a` (as `QFBound Δ e`), and
`A_W Δ = −A_W R̂`, then the points (all nonzero) have a fit, namely a positive multiple of
`R̂ + Δ`. -/
theorem hasEllipsoidFit_of_exactified (hd : 0 < d) {v : Fin m → Fin d → ℝ} {R Δ : Mat d}
    {a e : ℝ} (hR : LoewnerLB R a) (hΔ : QFBound Δ e) (hea : e < a)
    (hcorr : centeredMap (features v) Δ = -centeredMap (features v) R)
    (hv : ∀ i, v i ≠ 0) : HasEllipsoidFit v := by
  have hS : LoewnerLB (R + Δ) (a - e) := by
    have := hR.sub_QFBound hΔ.neg
    rwa [sub_neg_eq_add] at this
  have h0 : centeredMap (features v) (R + Δ) = 0 := by
    rw [map_add, hcorr, add_neg_cancel]
  exact hasEllipsoidFit_of_centered_zero hd hS (by linarith) h0 hv

/-- Range form: `-A_W R̂` lies in the range of `A_W`, and any preimage `Δ` with `‖Δ‖_op ≤ e < a`
finishes. -/
theorem hasEllipsoidFit_of_exactified_range (hd : 0 < d) {v : Fin m → Fin d → ℝ} {R : Mat d}
    {a e : ℝ} (hR : LoewnerLB R a) (hea : e < a) (hv : ∀ i, v i ≠ 0)
    (hex : ∃ Δ : Mat d, centeredMap (features v) Δ = -centeredMap (features v) R ∧
      QFBound Δ e) : HasEllipsoidFit v := by
  obtain ⟨Δ, hcorr, hΔ⟩ := hex
  exact hasEllipsoidFit_of_exactified hd hR hΔ hea hcorr hv

theorem neg_centeredMap_mem_range (Z : Fin n → Mat d) (R : Mat d) :
    -centeredMap Z R ∈ LinearMap.range (centeredMap Z) :=
  ⟨-R, map_neg _ _⟩

end EllipsoidFitting.TighterWindow
