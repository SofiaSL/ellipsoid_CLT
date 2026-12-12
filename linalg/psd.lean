import linalg.operators

/-!
# Psd

This module collects the following parts, each in its own section:

- `projection`: The projection `Π`, the identity perturbation `𝓡`, and the correction operators
- `psd`: Positive semidefiniteness and spectral glue
-/

/-! ## `projection` -/

section

/-!
# The projection `Π`, the identity perturbation `𝓡`, and the correction operators

Throughout, `hM : IsUnit (gramMatrix v).det`. Recall the junk values: if `M` is singular then
`M⁻¹ = 0`, so `Π = 0` and `𝓡 = 0`; `corrPrimal v 1 = 0`; `corrDual v 0 = 0`.

References: overview.tex; refutation_overview.tex; MP_appendix.tex 523–577.

## Main statements

* `Π` is the Frobenius-orthogonal projection onto `𝒮`: `projS_projS`,
  `frobInner_projS_comm`, `frobInner_pythagoras`.
* `𝓛 (I − 𝓡) = 𝟙` and `⟨Π I, I⟩ = d − ‖Π^⊥ I‖²`.
* Identities for the correction operators.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d m : ℕ} (v : Fin m → Fin d → ℝ)

/-! ### Auxiliary facts about `M⁻¹` -/

/-- `M⁻¹` is symmetric (with or without invertibility of `M`). -/
private theorem gramInv_transpose : ((gramMatrix v)⁻¹)ᵀ = (gramMatrix v)⁻¹ := by
  rw [transpose_nonsing_inv, (gramMatrix_isSymm v).eq]

/-- `(M⁻¹ a) ⬝ b = a ⬝ (M⁻¹ b)`. -/
private theorem gramInv_dotProduct_comm (a b : Fin m → ℝ) :
    ((gramMatrix v)⁻¹ *ᵥ a) ⬝ᵥ b = a ⬝ᵥ ((gramMatrix v)⁻¹ *ᵥ b) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, gramInv_transpose, dotProduct_comm]

/-- `M (M⁻¹ w) = w` for invertible `M`. -/
private theorem gram_mulVec_inv (hM : IsUnit (gramMatrix v).det) (w : Fin m → ℝ) :
    gramMatrix v *ᵥ ((gramMatrix v)⁻¹ *ᵥ w) = w := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]

/-- `M⁻¹ (M w) = w` for invertible `M`. -/
private theorem gramInv_mulVec_gram (hM : IsUnit (gramMatrix v).det) (w : Fin m → ℝ) :
    (gramMatrix v)⁻¹ *ᵥ (gramMatrix v *ᵥ w) = w := by
  rw [mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]

/-- `𝓛 (𝓛* M⁻¹ w) = w` for invertible `M`. -/
private theorem constraintMap_liftMap_inv (hM : IsUnit (gramMatrix v).det) (w : Fin m → ℝ) :
    constraintMap v (liftMap v ((gramMatrix v)⁻¹ *ᵥ w)) = w := by
  rw [constraintMap_liftMap, gram_mulVec_inv v hM]

/-! ### `Π` is a projection onto `𝒮` -/

theorem projS_apply (X : Mat d) :
    projS v X = liftMap v ((gramMatrix v)⁻¹ *ᵥ constraintMap v X) := rfl

theorem projPerp_apply (X : Mat d) : projPerp v X = X - projS v X := rfl

theorem projS_add_projPerp (X : Mat d) : projS v X + projPerp v X = X := by
  rw [projPerp_apply, add_sub_cancel]

/-- `Π X ∈ 𝒮` (no invertibility needed).

Paper: SDP operators; Π projection facts; 𝓛(I − 𝓡) = 𝟙. -/
theorem projS_mem (X : Mat d) : projS v X ∈ rankOneSpan v := liftMap_mem_rankOneSpan v _

/-- `𝓡 ∈ 𝒮` (no invertibility needed). -/
theorem calR_mem : calR v ∈ rankOneSpan v := liftMap_mem_rankOneSpan v _

/-- `𝓛 Π = 𝓛`.

Paper: SDP operators; Π projection facts; 𝓛(I − 𝓡) = 𝟙. -/
theorem constraintMap_projS (hM : IsUnit (gramMatrix v).det) (X : Mat d) :
    constraintMap v (projS v X) = constraintMap v X := by
  rw [projS_apply, constraintMap_liftMap_inv v hM]

/-- `𝓛 Π^⊥ = 0`.

Paper: SDP operators; Π projection facts; 𝓛(I − 𝓡) = 𝟙. -/
theorem constraintMap_projPerp (hM : IsUnit (gramMatrix v).det) (X : Mat d) :
    constraintMap v (projPerp v X) = 0 := by
  rw [projPerp_apply, map_sub, constraintMap_projS v hM, sub_self]

/-- `Π 𝓛* = 𝓛*`. -/
theorem projS_liftMap (hM : IsUnit (gramMatrix v).det) (w : Fin m → ℝ) :
    projS v (liftMap v w) = liftMap v w := by
  rw [projS_apply, constraintMap_liftMap, gramInv_mulVec_gram v hM]

/-- `Π` is the identity on `𝒮`.

Paper: SDP operators; Π projection facts; 𝓛(I − 𝓡) = 𝟙. -/
theorem projS_of_mem (hM : IsUnit (gramMatrix v).det) {X : Mat d} (hX : X ∈ rankOneSpan v) :
    projS v X = X := by
  obtain ⟨w, rfl⟩ := (mem_rankOneSpan_iff v).1 hX
  exact projS_liftMap v hM w

/-- `Π² = Π`.

Paper: SDP operators; Π projection facts; 𝓛(I − 𝓡) = 𝟙. -/
theorem projS_projS (hM : IsUnit (gramMatrix v).det) (X : Mat d) :
    projS v (projS v X) = projS v X :=
  projS_of_mem v hM (projS_mem v X)

/-! ### Orthogonality -/

/-- `Π` is self-adjoint for the Frobenius inner product (on all of `Mat d`). The
hypothesis on `M` is not needed (`M⁻¹` is symmetric even when it is the junk value `0`); it is
kept for uniformity with the other projection lemmas.

Paper: SDP operators; Π projection facts; 𝓛(I − 𝓡) = 𝟙. -/
theorem frobInner_projS_comm (_hM : IsUnit (gramMatrix v).det) (X Y : Mat d) :
    frobInner (projS v X) Y = frobInner X (projS v Y) := by
  rw [projS_apply, projS_apply, frobInner_liftMap_left, frobInner_liftMap_right,
    gramInv_dotProduct_comm]

/-- `⟨Π X, Π^⊥ Y⟩ = 0`. -/
theorem frobInner_projS_projPerp (hM : IsUnit (gramMatrix v).det) (X Y : Mat d) :
    frobInner (projS v X) (projPerp v Y) = 0 := by
  rw [projPerp_apply, frobInner_sub_right, frobInner_projS_comm v hM X (projS v Y),
    projS_projS v hM, frobInner_projS_comm v hM X Y, sub_self]

/-- **Pythagoras.** `‖X‖² = ‖Π X‖² + ‖Π^⊥ X‖²`.

Paper: SDP operators; Π projection facts; 𝓛(I − 𝓡) = 𝟙. -/
theorem frobInner_pythagoras (hM : IsUnit (gramMatrix v).det) (X : Mat d) :
    frobInner X X = frobInner (projS v X) (projS v X) + frobInner (projPerp v X) (projPerp v X) := by
  have hX : frobInner X X = frobInner (projS v X + projPerp v X) (projS v X + projPerp v X) := by
    rw [projS_add_projPerp]
  rw [hX, frobInner_add_left, frobInner_add_right, frobInner_add_right,
    frobInner_comm (projPerp v X) (projS v X), frobInner_projS_projPerp v hM, add_zero, zero_add]

/-- `⟨X, Π X⟩ = ‖Π X‖²`. -/
theorem frobInner_self_projS (hM : IsUnit (gramMatrix v).det) (X : Mat d) :
    frobInner X (projS v X) = frobInner (projS v X) (projS v X) := by
  rw [frobInner_projS_comm v hM X (projS v X), projS_projS v hM]

/-! ### The identity perturbation `𝓡` -/

/-- `𝓛 𝓡 = η`. -/
theorem constraintMap_calR (hM : IsUnit (gramMatrix v).det) : constraintMap v (calR v) = eta v :=
  constraintMap_liftMap_inv v hM (eta v)

/-- `𝓛 (I − 𝓡) = 𝟙` (overview.tex).

Paper: SDP operators; Π projection facts; 𝓛(I − 𝓡) = 𝟙. -/
theorem constraintMap_one_sub_calR (hM : IsUnit (gramMatrix v).det) :
    constraintMap v (1 - calR v) = 1 := by
  rw [map_sub, constraintMap_calR v hM, eta, sub_sub_cancel]

/-- `⟨Π I, I⟩ = d − ‖Π^⊥ I‖²`.

Paper: Def target-refutation-witness and its proposition (refutation:45, 88). -/
theorem frobInner_projS_one_one (hM : IsUnit (gramMatrix v).det) :
    frobInner (projS v 1) 1 = d - frobInner (projPerp v 1) (projPerp v 1) := by
  have h1 := frobInner_pythagoras v hM 1
  have h2 := frobInner_self_projS v hM 1
  rw [frobInner_one_one] at h1
  rw [frobInner_comm]
  linarith

/-! ### The correction operators -/

/-- `corr X + X = (1 − γ)⁻¹ Π^⊥ X` (no invertibility needed).

Paper: Correction primitive corr / corr_dual; eq:primal-dual-correction. -/
theorem corrPrimal_add_self {γ : ℝ} (hγ : γ ≠ 1) (X : Mat d) :
    corrPrimal v γ X + X = (1 - γ)⁻¹ • projPerp v X := by
  have h : (1 - γ)⁻¹ * (1 - γ) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hγ))
  simp only [corrPrimal, projPerp, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply]
  linear_combination (norm := module) (-h) • X

/-- `corr_dual X + X = γ⁻¹ Π X` (no invertibility needed).

Paper: Correction primitive corr / corr_dual; eq:primal-dual-correction. -/
theorem corrDual_add_self {γ : ℝ} (hγ : γ ≠ 0) (X : Mat d) :
    corrDual v γ X + X = γ⁻¹ • projS v X := by
  have h : γ⁻¹ * γ = 1 := inv_mul_cancel₀ hγ
  simp only [corrDual, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
  linear_combination (norm := module) (-h) • X

/-- `corr_dual = −ρ · corr_primal` (refutation_overview.tex:339).

Paper: Correction primitive corr / corr_dual; eq:primal-dual-correction. -/
theorem corrDual_eq_neg_dualRatio_smul_corrPrimal {γ : ℝ} (h0 : γ ≠ 0) (h1 : γ ≠ 1) (X : Mat d) :
    corrDual v γ X = -dualRatio γ • corrPrimal v γ X := by
  have h : dualRatio γ * (1 - γ)⁻¹ = γ⁻¹ := by
    rw [dualRatio]
    field_simp [sub_ne_zero.mpr (Ne.symm h1)]
  simp only [corrDual, corrPrimal, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply]
  linear_combination (norm := module) h • (γ • X - projS v X)

end EllipsoidFitting

end

/-! ## `psd` -/

section

/-!
# Positive semidefiniteness and spectral glue

Quadratic-form arithmetic for `QFBound` / `LoewnerLB` and the spectral mapping facts used for
the "Weyl step" of both witnesses.

## Main statements

* `posSemidef_iff_real`; `LoewnerLB.posSemidef`, `LoewnerLB.sub_QFBound`, `QFBound.*`.
* `spectrum_subset_Icc_of_QFBound` and `loewnerLB_aeval`: if `‖Q‖ ≤ r` and `p ≥ κ` on
  `[-r, r]` then `p(Q) ⪰ κ I`.
* `loewnerLB_cfc`: `f ≥ κ` on `spec Q` gives `f(Q) ⪰ κ I`; `QFBound_cfc`: `|f| ≤ r` on
  `spec Q` gives `QFBound (f(Q)) r`.

Junk-value warning: `cfc f Q = 0` for non-symmetric `Q`; the `cfc` lemmas carry `Q.IsSymm`.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Polynomial
open scoped NNReal ENNReal

namespace EllipsoidFitting

variable {d : ℕ}

/-! ### Elementary helpers -/

/-- `x ⬝ᵥ x ≥ 0` for real vectors. -/
lemma dot_self_nonneg (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simpa using dotProduct_star_self_nonneg x

/-- `x ⬝ᵥ x > 0` for nonzero real vectors. -/
private lemma dot_self_pos {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (dot_self_nonneg x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

/-- Quadratic form of `c • 1`. -/
private lemma dot_smul_one_mulVec (c : ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ ((c • (1 : Mat d)) *ᵥ x) = c * (x ⬝ᵥ x) := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]

/-- Real positive semidefiniteness: symmetric with nonnegative quadratic form.

Paper: "Weyl step": p(Q) ⪰ κ I from a spectral bound on Q and a floor of p. -/
theorem posSemidef_iff_real {A : Mat d} :
    A.PosSemidef ↔ A.IsSymm ∧ ∀ x : Fin d → ℝ, 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  simp

/-! ### Quadratic-form arithmetic -/

theorem LoewnerLB.posSemidef {A : Mat d} {a : ℝ} (h : LoewnerLB A a) (ha : 0 ≤ a) :
    A.PosSemidef :=
  posSemidef_iff_real.mpr
    ⟨h.1, fun x => le_trans (mul_nonneg ha (dot_self_nonneg x)) (h.2 x)⟩

/-- Paper: "Weyl step": p(Q) ⪰ κ I from a spectral bound on Q and a floor of p. -/
theorem LoewnerLB.sub_QFBound {A E : Mat d} {a e : ℝ} (h : LoewnerLB A a) (hE : QFBound E e) :
    LoewnerLB (A - E) (a - e) := by
  refine ⟨h.1.sub hE.1, fun x => ?_⟩
  have h1 := h.2 x
  have h2 := hE.2 x
  have h3 := le_abs_self (x ⬝ᵥ (E *ᵥ x))
  rw [sub_mulVec, dotProduct_sub]
  linarith

theorem LoewnerLB.smul {A : Mat d} {a c : ℝ} (h : LoewnerLB A a) (hc : 0 ≤ c) :
    LoewnerLB (c • A) (c * a) := by
  refine ⟨h.1.smul c, fun x => ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 x) hc

theorem QFBound.zero {e : ℝ} (he : 0 ≤ e) : QFBound (0 : Mat d) e :=
  ⟨isSymm_zero, fun x => by simpa using mul_nonneg he (dot_self_nonneg x)⟩

theorem QFBound.add {E F : Mat d} {e f : ℝ} (hE : QFBound E e) (hF : QFBound F f) :
    QFBound (E + F) (e + f) := by
  refine ⟨hE.1.add hF.1, fun x => ?_⟩
  rw [add_mulVec, dotProduct_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hE.2 x) (hF.2 x))

theorem QFBound.neg {E : Mat d} {e : ℝ} (hE : QFBound E e) : QFBound (-E) e := by
  refine ⟨hE.1.neg, fun x => ?_⟩
  rw [neg_mulVec, dotProduct_neg, abs_neg]
  exact hE.2 x

theorem QFBound.sub {E F : Mat d} {e f : ℝ} (hE : QFBound E e) (hF : QFBound F f) :
    QFBound (E - F) (e + f) := by
  rw [sub_eq_add_neg]
  exact hE.add hF.neg

theorem QFBound.smul {E : Mat d} {e : ℝ} (hE : QFBound E e) (c : ℝ) :
    QFBound (c • E) (|c| * e) := by
  refine ⟨hE.1.smul c, fun x => ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hE.2 x) (abs_nonneg c)

theorem QFBound.sum {ι : Type*} (s : Finset ι) {E : ι → Mat d} {e : ι → ℝ}
    (h : ∀ i ∈ s, QFBound (E i) (e i)) : QFBound (∑ i ∈ s, E i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using QFBound.zero (d := d) le_rfl
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem QFBound.mono {E : Mat d} {e f : ℝ} (hE : QFBound E e) (hef : e ≤ f) : QFBound E f :=
  ⟨hE.1, fun x => (hE.2 x).trans (mul_le_mul_of_nonneg_right hef (dot_self_nonneg x))⟩

/-! ### Spectral facts -/

/-- The spectrum of a matrix with `QFBound Q r` lies in `[-r, r]`.

Paper: "Weyl step": p(Q) ⪰ κ I from a spectral bound on Q and a floor of p. -/
theorem spectrum_subset_Icc_of_QFBound {Q : Mat d} {r : ℝ} (hQ : QFBound Q r) :
    spectrum ℝ Q ⊆ Set.Icc (-r) r := by
  intro μ hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← exists_mulVec_eq_zero_iff] at hμ
  obtain ⟨u, hu0, hu⟩ := hμ
  have hQu : Q *ᵥ u = μ • u := by
    rw [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_eq_zero] at hu
    exact hu.symm
  have hb := hQ.2 u
  rw [hQu, dotProduct_smul, smul_eq_mul, abs_mul] at hb
  have hpos := dot_self_pos hu0
  rw [abs_of_pos hpos] at hb
  have habs : |μ| ≤ r := le_of_mul_le_mul_right hb hpos
  exact abs_le.mp habs

open scoped MatrixOrder in
/-- `κ • 1 ≤ A` in the Loewner order gives `LoewnerLB A κ`. -/
private lemma loewnerLB_of_le {A : Mat d} {κ : ℝ} (h : κ • (1 : Mat d) ≤ A) : LoewnerLB A κ := by
  have hsub : (A - κ • (1 : Mat d)).PosSemidef := h
  obtain ⟨hsymm, hquad⟩ := posSemidef_iff_real.mp hsub
  refine ⟨by simpa using hsymm.add ((isSymm_one (α := ℝ) (n := Fin d)).smul κ), fun x => ?_⟩
  have := hquad x
  rw [sub_mulVec, dotProduct_sub, dot_smul_one_mulVec] at this
  linarith

/-- A real symmetric matrix is self-adjoint (the `cfc` predicate). -/
private lemma isSelfAdjoint_of_isSymm {Q : Mat d} (hQ : Q.IsSymm) : IsSelfAdjoint Q :=
  (isHermitian_iff_isSymm.mpr hQ).isSelfAdjoint

open scoped MatrixOrder in
/-- `f ≥ κ` on the spectrum of a symmetric `Q` implies `cfc f Q ⪰ κ I`. -/
theorem loewnerLB_cfc {Q : Mat d} (hQ : Q.IsSymm) {f : ℝ → ℝ} {κ : ℝ}
    (hf : ∀ x ∈ spectrum ℝ Q, κ ≤ f x) : LoewnerLB (cfc f Q) κ := by
  apply loewnerLB_of_le
  rw [← Algebra.algebraMap_eq_smul_one]
  exact algebraMap_le_cfc f κ Q hf ((Matrix.finite_spectrum Q).continuousOn f)
    (isSelfAdjoint_of_isSymm hQ)

/-- **Spectral bound via `cfc`.** If `Q` is symmetric and `|f| ≤ r` on `spec Q`, then
`QFBound (cfc f Q) r`. (Two applications of `loewnerLB_cfc`.) For `d = 0` this holds for every
`r`, consistently with `QFBound`. -/
theorem QFBound_cfc {Q : Mat d} (hQ : Q.IsSymm) {f : ℝ → ℝ} {r : ℝ}
    (hf : ∀ x ∈ spectrum ℝ Q, |f x| ≤ r) : QFBound (cfc f Q) r := by
  have h1 : LoewnerLB (cfc f Q) (-r) :=
    loewnerLB_cfc hQ fun x hx => (abs_le.mp (hf x hx)).1
  have h2 : LoewnerLB (cfc (fun x => -f x) Q) (-r) :=
    loewnerLB_cfc hQ fun x hx => by linarith [(abs_le.mp (hf x hx)).2]
  rw [cfc_neg f Q] at h2
  refine ⟨h1.1, fun x => abs_le.mpr ⟨?_, ?_⟩⟩
  · have := h1.2 x
    linarith
  · have := h2.2 x
    rw [neg_mulVec, dotProduct_neg] at this
    linarith

/-- **Spectral mapping.** If `QFBound Q r` and `p ≥ κ` on `[-r, r]` then `p(Q) ⪰ κ I`.

Paper: "Weyl step": p(Q) ⪰ κ I from a spectral bound on Q and a floor of p. -/
theorem loewnerLB_aeval {Q : Mat d} {r κ : ℝ} (hQ : QFBound Q r) (p : ℝ[X])
    (hp : ∀ x ∈ Set.Icc (-r) r, κ ≤ p.eval x) : LoewnerLB (aeval Q p) κ := by
  rw [← cfc_polynomial p Q (isSelfAdjoint_of_isSymm hQ.1)]
  exact loewnerLB_cfc hQ.1 fun x hx => hp x (spectrum_subset_Icc_of_QFBound hQ hx)

end EllipsoidFitting

end
