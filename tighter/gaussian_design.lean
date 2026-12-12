import tighter.gaussian_rotation
import tighter.gaussian_gap
import tighter.gaussian_fit

/-!
# The Gaussian matrix design and Gaussian widths

The ambient Euclidean space is `MatE d = EuclideanSpace ℝ (Fin d × Fin d)` (`d × d` matrices with
the Frobenius inner product). Its standard Gaussian `X` has i.i.d. `N(0,1)` entries; its symmetric
part `(X + Xᵀ)/2` is the Frobenius-standard symmetric Gaussian `Γ` (diagonal variance `1`,
off-diagonal variance `1/2`), and the feature `G = √(2/d) Γ` has diagonal variance `2/d` and
off-diagonal variance `1/d`, as in `mathematical_setup.features`. For symmetric `R`,
`⟨X, R⟩ = ⟨Γ, R⟩`.

Unconditional content: the dictionary `toMat`/`ofMat`, `inner_ofMat`, `norm_sq_ofMat`,
`frobInner_symPart`, the target sets `psdSphere` and `boxSphere` with their compactness,
nonemptiness and unit-norm properties, and the definitions `gaussNormMean`, `gaussWidth`.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

/-- `d × d` matrices with the Frobenius inner product. -/
abbrev MatE (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

variable {d : ℕ}

/-- The matrix of a vector of `MatE d`. -/
def toMat (x : MatE d) : Mat d := Matrix.of fun i j => x (i, j)

/-- The vector of a matrix. -/
def ofMat (R : Mat d) : MatE d := toLp 2 fun p => R p.1 p.2

@[simp] theorem toMat_ofMat (R : Mat d) : toMat (ofMat R) = R := by
  ext i j; rfl

@[simp] theorem ofMat_toMat (x : MatE d) : ofMat (toMat x) = x := by
  ext p; rfl

theorem inner_ofMat (x : MatE d) (R : Mat d) : ⟪x, ofMat R⟫ = frobInner (toMat x) R := by
  rw [frobInner_eq_sum, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [toMat, ofMat, of_apply, RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  simp [mul_comm]

theorem norm_sq_ofMat (R : Mat d) : ‖ofMat R‖ ^ 2 = frobInner R R := by
  rw [← real_inner_self_eq_norm_sq, inner_ofMat, toMat_ofMat]

theorem continuous_toMat : Continuous (toMat (d := d)) := by
  unfold toMat
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (PiLp.continuous_apply 2 _ (i, j))

/-- The symmetric part `(A + Aᵀ)/2`. -/
noncomputable def symPart (A : Mat d) : Mat d := (1 / 2 : ℝ) • (A + Aᵀ)

theorem frobInner_symPart (A : Mat d) {R : Mat d} (hR : R.IsSymm) :
    frobInner (symPart A) R = frobInner A R := by
  simp only [frobInner_eq_sum, symPart, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]
  have hRt : ∀ i j, R i j = R j i := fun i j => by
    have := congrFun (congrFun hR j) i; simpa [transpose_apply] using this
  have : ∑ i, ∑ j, A j i * R i j = ∑ i, ∑ j, A i j * R i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [hRt]
  rw [show (∑ i, ∑ j, 1 / 2 * (A i j + A j i) * R i j) =
      1 / 2 * (∑ i, ∑ j, A i j * R i j) + 1 / 2 * (∑ i, ∑ j, A j i * R i j) by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring, this]
  ring

/-- The Gaussian features `Gᵢ = √(2/d) (Xᵢ + Xᵢᵀ)/2` of a design `X`. -/
noncomputable def featG {n : ℕ} (X : Fin n → MatE d) (i : Fin n) : Mat d :=
  Real.sqrt (2 / d) • symPart (toMat (X i))

/-! ## Gaussian widths -/

/-- `E ‖g_k‖` for `g_k` standard Gaussian in `ℝᵏ`. -/
noncomputable def gaussNormMean (k : ℕ) : ℝ :=
  ∫ y, ‖y‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin k)))

/-- The Gaussian width `w(T) = E sup_{v ∈ T} ⟨g, v⟩`. -/
noncomputable def gaussWidth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (T : Set E) : ℝ :=
  ∫ g, sSup ((fun v => ⟪g, v⟫) '' T) ∂(stdGaussian E)

/-! ## The target sets -/

/-- PSD matrices of unit Frobenius norm (GAP_G). -/
def psdSphere (d : ℕ) : Set (MatE d) := {v | (toMat v).PosSemidef ∧ ‖v‖ = 1}

/-- The box `B'` intersected with the Frobenius sphere (FIT_G). It contains `T_κ`. -/
def boxSphere (d : ℕ) (f : ℝ) : Set (MatE d) := {v | toMat v ∈ fitBox d f ∧ ‖v‖ = 1}

theorem posSemidef_iff_loewnerLB_zero {R : Mat d} : R.PosSemidef ↔ LoewnerLB R 0 := by
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm]
  simp [LoewnerLB]

theorem isCompact_psdSphere : IsCompact (psdSphere d) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {v : MatE d | LoewnerLB (toMat v) 0} :=
      (isClosed_loewnerLB 0).preimage continuous_toMat
    have h2 : IsClosed {v : MatE d | ‖v‖ = 1} := isClosed_eq continuous_norm continuous_const
    have : psdSphere d = {v : MatE d | LoewnerLB (toMat v) 0} ∩ {v | ‖v‖ = 1} := by
      ext v; simp [psdSphere, posSemidef_iff_loewnerLB_zero]
    rw [this]; exact h1.inter h2
  · exact (Metric.isBounded_closedBall (x := (0 : MatE d)) (r := 1)).subset fun v hv => by
      simp [hv.2]

theorem isCompact_boxSphere (f : ℝ) : IsCompact (boxSphere d f) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {v : MatE d | toMat v ∈ fitBox d f} :=
      (isCompact_specBox _ _ _).isClosed.preimage continuous_toMat
    have h2 : IsClosed {v : MatE d | ‖v‖ = 1} := isClosed_eq continuous_norm continuous_const
    exact h1.inter h2
  · exact (Metric.isBounded_closedBall (x := (0 : MatE d)) (r := 1)).subset fun v hv => by
      simp [hv.2]

theorem norm_ofMat_identity (hd : 0 < d) :
    ‖ofMat ((1 / Real.sqrt d) • (1 : Mat d))‖ = 1 := by
  have h := norm_sq_ofMat ((1 / Real.sqrt d) • (1 : Mat d))
  rw [frobInner_smul_smul] at h
  have h1 : frobInner (1 : Mat d) 1 = d := by
    rw [frobInner, transpose_one, Matrix.mul_one, trace_one, Fintype.card_fin]
  rw [h1, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [one_pow, div_mul_cancel₀ _ hd'] at h
  have := norm_nonneg (ofMat ((1 / Real.sqrt d) • (1 : Mat d)))
  nlinarith [sq_nonneg (‖ofMat ((1 / Real.sqrt d) • (1 : Mat d))‖ - 1)]

theorem psdSphere_nonempty (hd : 0 < d) : (psdSphere d).Nonempty := by
  refine ⟨ofMat ((1 / Real.sqrt d) • (1 : Mat d)), ?_, norm_ofMat_identity hd⟩
  rw [toMat_ofMat]
  exact PosSemidef.one.smul (by positivity)

theorem boxSphere_nonempty (hd : 0 < d) {f : ℝ} (hf0 : 0 < f) : (boxSphere d f).Nonempty :=
  ⟨ofMat ((1 / Real.sqrt d) • (1 : Mat d)), by
    rw [toMat_ofMat]; exact identity_mem_specBox hd (kappaOf_ge_one hf0),
    norm_ofMat_identity hd⟩

/-- `T_κ ⊆ boxSphere` (through `ofMat`). -/
theorem ofMat_targetT_subset (hd : 0 < d) {f : ℝ} (hf0 : 0 < f) :
    ofMat '' targetT d (kappaOf f) ⊆ boxSphere d f := by
  rintro _ ⟨R, hR, rfl⟩
  refine ⟨by rw [toMat_ofMat]; exact T_subset_specBox hd (kappaOf_pos hf0) hR, ?_⟩
  have h := norm_sq_ofMat R
  rw [hR.1] at h
  have := norm_nonneg (ofMat R)
  nlinarith [sq_nonneg (‖ofMat R‖ - 1)]

end EllipsoidFitting.TighterWindow
