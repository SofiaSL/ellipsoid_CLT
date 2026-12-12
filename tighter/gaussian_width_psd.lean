import tighter.gaussian_design

/-!
# The Gaussian width of the PSD cone: `w(PSD ∩ S_F) ≤ √μ_d` (proved)

For `x ∈ MatE d` (a `d × d` matrix with i.i.d. `N(0,1)` entries under `stdGaussian`) let
`coneSup x = sup {⟨x, v⟩ : toMat v ⪰ 0, ‖v‖ ≤ 1}`. We prove:

* `coneSup_lipschitz`: `coneSup` is 1-Lipschitz (hence measurable);
* `coneSup_eq_of_spec`: if `S = (X + Xᵀ)/2 = U diag(λ) Uᵀ`, then `coneSup x = ‖S₊‖_F` and
  `coneSup (-x) = ‖S₋‖_F`; hence `coneSup_sq_add_neg`: `coneSup x² + coneSup (-x)² = ‖S‖_F²`;
* `integral_frob_symPart`: `E ‖S‖_F² = d(d+1)/2 = D_d`;
* `integral_coneSup_sq`: using the symmetry `x ↦ -x` of `stdGaussian`, `E coneSup² = μ_d`;
* `gaussWidth_psdSphere_le`: `w(PSD ∩ S_F) ≤ E coneSup ≤ √μ_d`.
-/

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

@[simp] theorem toMat_zero : toMat (0 : MatE d) = 0 := by ext i j; rfl

@[simp] theorem toMat_neg (x : MatE d) : toMat (-x) = -toMat x := by ext i j; rfl

/-- PSD matrices in the closed unit Frobenius ball. -/
def psdBall (d : ℕ) : Set (MatE d) := {v | (toMat v).PosSemidef ∧ ‖v‖ ≤ 1}

/-- `coneSup x = sup_{v ∈ psdBall} ⟨x, v⟩`. -/
noncomputable def coneSup (x : MatE d) : ℝ := sSup ((fun v => ⟪x, v⟫) '' psdBall d)

theorem zero_mem_psdBall : (0 : MatE d) ∈ psdBall d :=
  ⟨by rw [toMat_zero]; exact PosSemidef.zero, by simp⟩

theorem psdBall_nonempty : ((fun v => ⟪(0 : MatE d), v⟫) '' psdBall d).Nonempty :=
  ⟨_, 0, zero_mem_psdBall, rfl⟩

theorem inner_le_norm_of_mem_psdBall (x : MatE d) {v : MatE d} (hv : v ∈ psdBall d) :
    ⟪x, v⟫ ≤ ‖x‖ :=
  (real_inner_le_norm x v).trans (mul_le_of_le_one_right (norm_nonneg x) hv.2)

theorem bddAbove_cone (x : MatE d) : BddAbove ((fun v => ⟪x, v⟫) '' psdBall d) :=
  ⟨‖x‖, by rintro _ ⟨v, hv, rfl⟩; exact inner_le_norm_of_mem_psdBall x hv⟩

theorem le_coneSup (x : MatE d) {v : MatE d} (hv : v ∈ psdBall d) : ⟪x, v⟫ ≤ coneSup x :=
  le_csSup (bddAbove_cone x) ⟨v, hv, rfl⟩

theorem coneSup_nonneg (x : MatE d) : 0 ≤ coneSup x := by
  have := le_coneSup x (zero_mem_psdBall (d := d)); simpa using this

theorem coneSup_le_norm (x : MatE d) : coneSup x ≤ ‖x‖ :=
  csSup_le ⟨_, 0, zero_mem_psdBall, rfl⟩ (by
    rintro _ ⟨v, hv, rfl⟩; exact inner_le_norm_of_mem_psdBall x hv)

theorem coneSup_lipschitz : LipschitzWith 1 (coneSup (d := d)) := by
  refine LipschitzWith.of_le_add fun x y => ?_
  refine csSup_le ⟨_, 0, zero_mem_psdBall, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  have h1 := le_coneSup y hv
  have h2 := inner_le_norm_of_mem_psdBall (x - y) hv
  have : ⟪x, v⟫ = ⟪y, v⟫ + ⟪x - y, v⟫ := by rw [inner_sub_left]; ring
  show ⟪x, v⟫ ≤ _
  rw [this, dist_eq_norm]; linarith

theorem continuous_coneSup : Continuous (coneSup (d := d)) := coneSup_lipschitz.continuous

/-! ## Spectral evaluation -/

theorem specMat_sub {R : Mat d} (hR : R.IsHermitian) (φ ψ : Fin d → ℝ) :
    specMat hR (fun i => φ i - ψ i) = specMat hR φ - specMat hR ψ := by
  unfold specMat
  have : diagonal (fun i => φ i - ψ i) = diagonal φ - diagonal ψ := by
    ext i j; by_cases h : i = j <;> simp [diagonal, h]
  rw [this, Matrix.mul_sub, Matrix.sub_mul]

theorem frobInner_sub_left (A B P : Mat d) :
    frobInner (A - B) P = frobInner A P - frobInner B P := by
  simp only [frobInner_eq_sum, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- `⟨U diag(ψ) Uᵀ, P⟩ ≥ 0` for `ψ ≥ 0`, `P ⪰ 0`. -/
theorem frobInner_specMat_nonneg {R : Mat d} (hR : R.IsHermitian) {ψ : Fin d → ℝ}
    (hψ : ∀ i, 0 ≤ ψ i) {P : Mat d} (hP : P.PosSemidef) : 0 ≤ frobInner (specMat hR ψ) P := by
  set U := eigU hR
  have hM : (Uᵀ * P * U).PosSemidef := by
    have := hP.conjTranspose_mul_mul_same U
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  have : frobInner (specMat hR ψ) P = ∑ i, ψ i * (Uᵀ * P * U) i i := by
    unfold frobInner
    rw [(specMat_isSymm hR ψ).eq]
    unfold specMat
    rw [show U * diagonal ψ * Uᵀ * P = U * (diagonal ψ * (Uᵀ * P)) by
      simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc]
    simp only [trace, diag, diagonal_mul]
  rw [this]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hψ i) hM.diag_nonneg

theorem norm_ofMat_specMat {R : Mat d} (hR : R.IsHermitian) (φ : Fin d → ℝ) :
    ‖ofMat (specMat hR φ)‖ = Real.sqrt (∑ i, φ i ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_ofMat, frobInner_specMat]
  simp only [sq]

/-- **Spectral evaluation of `coneSup`.** -/
theorem coneSup_eq_of_spec (x : MatE d) {S : Mat d} (hS : S.IsHermitian) (φ ψ : Fin d → ℝ)
    (hφ : ∀ i, 0 ≤ φ i) (hψ : ∀ i, 0 ≤ ψ i) (hφψ : ∀ i, φ i * ψ i = 0)
    (hx : ∀ v : MatE d, (toMat v).IsSymm →
      ⟪x, v⟫ = frobInner (specMat hS φ) (toMat v) - frobInner (specMat hS ψ) (toMat v)) :
    coneSup x = Real.sqrt (∑ i, φ i ^ 2) := by
  set a := Real.sqrt (∑ i, φ i ^ 2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  apply le_antisymm
  · refine csSup_le ⟨_, 0, zero_mem_psdBall, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    have hsym : (toMat v).IsSymm := (isHermitian_iff_isSymm).mp hv.1.1
    show ⟪x, v⟫ ≤ a
    rw [hx v hsym]
    have h1 := frobInner_specMat_nonneg hS hψ hv.1
    have h2 : frobInner (specMat hS φ) (toMat v) ≤ a := by
      have e : frobInner (specMat hS φ) (toMat v) = ⟪v, ofMat (specMat hS φ)⟫ := by
        rw [inner_ofMat, frobInner_comm]
      rw [e]
      calc ⟪v, ofMat (specMat hS φ)⟫ ≤ ‖v‖ * ‖ofMat (specMat hS φ)‖ := real_inner_le_norm _ _
        _ ≤ 1 * a := by
          rw [norm_ofMat_specMat]
          exact mul_le_mul_of_nonneg_right hv.2 ha0
        _ = a := one_mul a
    linarith
  · rcases eq_or_lt_of_le ha0 with h0 | hpos
    · rw [← h0]; exact coneSup_nonneg x
    set v := ofMat ((1 / a) • specMat hS φ)
    have hvP : (toMat v).PosSemidef := by
      rw [toMat_ofMat]
      refine PosSemidef.smul ?_ (by positivity)
      exact posSemidef_iff_loewnerLB_zero.mpr (loewnerLB_specMat hS hφ)
    have hvn : ‖v‖ = 1 := by
      have : ‖v‖ ^ 2 = 1 := by
        rw [norm_sq_ofMat, frobInner_smul_smul, frobInner_specMat]
        have : ∑ i, φ i * φ i = a ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]; simp only [sq]
        rw [this]; field_simp
      nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - 1)]
    have hval : ⟪x, v⟫ = a := by
      rw [hx v (by rw [toMat_ofMat]; exact (specMat_isSymm hS φ).smul _), toMat_ofMat,
        frobInner_smul_right, frobInner_smul_right, frobInner_specMat, frobInner_specMat]
      have e1 : ∑ i, φ i * φ i = a ^ 2 := by
        rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]; simp only [sq]
      have e2 : ∑ i, ψ i * φ i = 0 := Finset.sum_eq_zero fun i _ => by rw [mul_comm]; exact hφψ i
      rw [e1, e2, mul_zero, sub_zero]; field_simp
    rw [← hval]
    exact le_coneSup x ⟨hvP, hvn.le⟩

theorem symPart_isHermitian (A : Mat d) : (symPart A).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  simp only [symPart, transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- **`coneSup x² + coneSup(-x)² = ‖(X + Xᵀ)/2‖_F²`.** -/
theorem coneSup_sq_add_neg (x : MatE d) :
    coneSup x ^ 2 + coneSup (-x) ^ 2 = frobInner (symPart (toMat x)) (symPart (toMat x)) := by
  set S := symPart (toMat x)
  have hS := symPart_isHermitian (toMat x)
  set lam := hS.eigenvalues
  set φ : Fin d → ℝ := fun i => max (lam i) 0
  set ψ : Fin d → ℝ := fun i => max (-lam i) 0
  have hφ : ∀ i, 0 ≤ φ i := fun i => le_max_right _ _
  have hψ : ∀ i, 0 ≤ ψ i := fun i => le_max_right _ _
  have hφψ : ∀ i, φ i * ψ i = 0 := by
    intro i; rcases le_total (lam i) 0 with h | h
    · simp [φ, max_eq_right h]
    · simp [ψ, max_eq_right (neg_nonpos.mpr h)]
  have hdiff : (fun i => φ i - ψ i) = lam := by
    funext i; rcases le_total (lam i) 0 with h | h
    · simp [φ, ψ, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    · simp [φ, ψ, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  have hSeq : S = specMat hS φ - specMat hS ψ := by
    rw [← specMat_sub, hdiff]; exact eq_specMat_eigenvalues hS
  have hpair : ∀ v : MatE d, (toMat v).IsSymm → ⟪x, v⟫ = frobInner S (toMat v) := by
    intro v hv
    conv_lhs => rw [← ofMat_toMat v]
    rw [inner_ofMat, frobInner_symPart _ hv]
  have h1 : coneSup x = Real.sqrt (∑ i, φ i ^ 2) :=
    coneSup_eq_of_spec x hS φ ψ hφ hψ hφψ fun v hv => by
      rw [hpair v hv, hSeq, frobInner_sub_left]
  have h2 : coneSup (-x) = Real.sqrt (∑ i, ψ i ^ 2) :=
    coneSup_eq_of_spec (-x) hS ψ φ hψ hφ (fun i => by rw [mul_comm]; exact hφψ i) fun v hv => by
      rw [inner_neg_left, hpair v hv, hSeq, frobInner_sub_left]; ring
  rw [h1, h2, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  have : frobInner S S = ∑ i, lam i ^ 2 := by
    have e : frobInner S S = frobInner (specMat hS lam) (specMat hS lam) :=
      congrArg (fun X => frobInner X X) (eq_specMat_eigenvalues hS)
    rw [e, frobInner_specMat]; simp only [sq]
  rw [this, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rcases le_total (lam i) 0 with h | h
  · simp only [φ, ψ, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  · simp only [φ, ψ, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

/-! ## Second moments -/

theorem frob_symPart_eq (x : MatE d) :
    frobInner (symPart (toMat x)) (symPart (toMat x)) =
      1 / 2 * ∑ i, ∑ j, x (i, j) * x (i, j) + 1 / 2 * ∑ i, ∑ j, x (i, j) * x (j, i) := by
  simp only [frobInner_eq_sum, symPart, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul, toMat, of_apply]
  have hsw : ∑ i, ∑ j, x (j, i) * x (j, i) = ∑ i, ∑ j, x (i, j) * x (i, j) := Finset.sum_comm
  have hsw2 : ∑ i, ∑ j, x (j, i) * x (i, j) = ∑ i, ∑ j, x (i, j) * x (j, i) := by
    rw [Finset.sum_comm]
  have : ∀ i j, 1 / 2 * (x (i, j) + x (j, i)) * (1 / 2 * (x (i, j) + x (j, i))) =
      1 / 4 * (x (i, j) * x (i, j)) + 1 / 4 * (x (j, i) * x (j, i)) +
        1 / 4 * (x (i, j) * x (j, i)) + 1 / 4 * (x (j, i) * x (i, j)) := fun i j => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsw, hsw2]
  ring

theorem coord_eq_inner (x : MatE d) (p : Fin d × Fin d) :
    x p = ⟪EuclideanSpace.single p (1 : ℝ), x⟫ := by
  simp [EuclideanSpace.inner_single_left]

theorem integral_inner_mul_inner (u w : MatE d) :
    ∫ z, ⟪u, z⟫ * ⟪w, z⟫ ∂(stdGaussian (MatE d)) = ⟪u, w⟫ := by
  have h := covarianceBilin_apply (μ := stdGaussian (MatE d)) IsGaussian.memLp_two_id u w
  rw [covarianceBilin_stdGaussian] at h
  simp only [id_eq, integral_id_stdGaussian, sub_zero] at h
  rw [← h]; rfl

theorem integrable_inner_mul_inner (u w : MatE d) :
    Integrable (fun z => ⟪u, z⟫ * ⟪w, z⟫) (stdGaussian (MatE d)) := by
  have hu : MemLp (fun z : MatE d => ⟪u, z⟫) 2 (stdGaussian (MatE d)) :=
    (innerSL ℝ u).comp_memLp' IsGaussian.memLp_two_id
  have hw : MemLp (fun z : MatE d => ⟪w, z⟫) 2 (stdGaussian (MatE d)) :=
    (innerSL ℝ w).comp_memLp' IsGaussian.memLp_two_id
  exact hu.integrable_mul hw

theorem integral_coord_mul (p q : Fin d × Fin d) :
    ∫ z : MatE d, z p * z q ∂(stdGaussian (MatE d)) = if p = q then 1 else 0 := by
  simp_rw [coord_eq_inner _ p, coord_eq_inner _ q]
  rw [integral_inner_mul_inner, EuclideanSpace.inner_single_left]
  by_cases h : p = q <;> simp [h]

theorem integrable_coord_mul (p q : Fin d × Fin d) :
    Integrable (fun z : MatE d => z p * z q) (stdGaussian (MatE d)) := by
  simp_rw [coord_eq_inner _ p, coord_eq_inner _ q]
  exact integrable_inner_mul_inner _ _

/-- `E ‖(X + Xᵀ)/2‖_F² = d(d+1)/2`. -/
theorem integral_frob_symPart :
    ∫ x : MatE d, frobInner (symPart (toMat x)) (symPart (toMat x)) ∂(stdGaussian (MatE d)) =
      (d * (d + 1) / 2 : ℝ) := by
  simp_rw [frob_symPart_eq]
  have hi : ∀ (f : Fin d → Fin d → Fin d × Fin d) (g : Fin d → Fin d → Fin d × Fin d),
      Integrable (fun x : MatE d => ∑ i, ∑ j, x (f i j) * x (g i j)) (stdGaussian (MatE d)) :=
    fun f g => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_coord_mul _ _
  have hgen : ∀ (f : Fin d → Fin d → Fin d × Fin d) (g : Fin d → Fin d → Fin d × Fin d),
      ∫ x : MatE d, ∑ i, ∑ j, x (f i j) * x (g i j) ∂(stdGaussian (MatE d)) =
        ∑ i, ∑ j, (if f i j = g i j then (1 : ℝ) else 0) := by
    intro f g
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_coord_mul (f i j) (g i j)]
    apply Finset.sum_congr rfl; intro i _
    rw [integral_finsetSum _ fun j _ => integrable_coord_mul (f i j) (g i j)]
    apply Finset.sum_congr rfl; intro j _
    exact integral_coord_mul _ _
  rw [integral_add ((hi (fun i j => (i, j)) (fun i j => (i, j))).const_mul _)
      ((hi (fun i j => (i, j)) (fun i j => (j, i))).const_mul _),
    integral_const_mul, integral_const_mul, hgen (fun i j => (i, j)) (fun i j => (i, j)),
    hgen (fun i j => (i, j)) (fun i j => (j, i))]
  have h2 : ∑ i : Fin d, ∑ j : Fin d, (if ((i, j) : Fin d × Fin d) = (j, i) then (1 : ℝ) else 0)
      = d := by
    have : ∀ i j : Fin d, (((i, j) : Fin d × Fin d) = (j, i)) ↔ j = i := by
      intro i j; simp only [Prod.mk.injEq]; constructor
      · rintro ⟨h, -⟩; exact h.symm
      · rintro rfl; exact ⟨rfl, rfl⟩
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [h2]
  simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-! ## Symmetry and the second moment of `coneSup` -/

theorem stdGaussian_map_neg : (stdGaussian (MatE d)).map (fun x => -x) = stdGaussian (MatE d) := by
  have := stdGaussian_map (E := MatE d) (LinearIsometryEquiv.neg ℝ)
  simpa using this

theorem integrable_coneSup_sq :
    Integrable (fun x : MatE d => coneSup x ^ 2) (stdGaussian (MatE d)) := by
  have hn : Integrable (fun x : MatE d => ‖x‖ ^ 2) (stdGaussian (MatE d)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (MatE d))).integrable_norm_pow (by norm_num)
  refine hn.mono' (continuous_coneSup.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (coneSup_nonneg x) (coneSup_le_norm x) 2

theorem integrable_coneSup : Integrable (coneSup (d := d)) (stdGaussian (MatE d)) := by
  have hn : Integrable (fun x : MatE d => ‖x‖) (stdGaussian (MatE d)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (MatE d))).integrable one_le_two |>.norm
  refine hn.mono' continuous_coneSup.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (coneSup_nonneg x)]
  exact coneSup_le_norm x

theorem integrable_coneSup_neg_sq :
    Integrable (fun x : MatE d => coneSup (-x) ^ 2) (stdGaussian (MatE d)) := by
  have hn : Integrable (fun x : MatE d => ‖x‖ ^ 2) (stdGaussian (MatE d)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (MatE d))).integrable_norm_pow (by norm_num)
  refine hn.mono' ((continuous_coneSup.comp continuous_neg).pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have := pow_le_pow_left₀ (coneSup_nonneg (-x)) (coneSup_le_norm (-x)) 2
  simpa [norm_neg] using this

/-- **`E coneSup² = μ_d`.** -/
theorem integral_coneSup_sq :
    ∫ x : MatE d, coneSup x ^ 2 ∂(stdGaussian (MatE d)) = muD d := by
  have hneg : ∫ x : MatE d, coneSup (-x) ^ 2 ∂(stdGaussian (MatE d)) =
      ∫ x : MatE d, coneSup x ^ 2 ∂(stdGaussian (MatE d)) := by
    conv_rhs => rw [← stdGaussian_map_neg]
    rw [integral_map (φ := fun x : MatE d => -x) measurable_neg.aemeasurable
      (f := fun x => coneSup x ^ 2) (continuous_coneSup.pow 2).aestronglyMeasurable]
  have h2 := integral_frob_symPart (d := d)
  simp_rw [← coneSup_sq_add_neg] at h2
  rw [integral_add integrable_coneSup_sq integrable_coneSup_neg_sq, hneg] at h2
  unfold muD; linarith

/-- **PSD-cone width**: `w(PSD ∩ S_F) ≤ √μ_d` (for `d > 0`). -/
theorem gaussWidth_psdSphere_le (hd : 0 < d) : gaussWidth (psdSphere d) ≤ Real.sqrt (muD d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hμ : 0 < muD d := by unfold muD; positivity
  set c := Real.sqrt (muD d)
  have hc : 0 < c := Real.sqrt_pos.mpr hμ
  have hc2 : c ^ 2 = muD d := Real.sq_sqrt hμ.le
  -- `∫ coneSup ≤ c`
  have hcone : ∫ x, coneSup x ∂(stdGaussian (MatE d)) ≤ c := by
    have hpt : ∀ x : MatE d, coneSup x ≤ (coneSup x ^ 2 + c ^ 2) / (2 * c) := by
      intro x; rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (coneSup x - c)]
    calc ∫ x, coneSup x ∂(stdGaussian (MatE d))
        ≤ ∫ x, (coneSup x ^ 2 + c ^ 2) / (2 * c) ∂(stdGaussian (MatE d)) :=
          integral_mono integrable_coneSup
            ((integrable_coneSup_sq.add (integrable_const _)).div_const _) hpt
      _ = c := by
          rw [integral_div, integral_add integrable_coneSup_sq (integrable_const _),
            integral_coneSup_sq, integral_const, ← hc2]
          simp; field_simp; ring
  -- pointwise: sup over the sphere ≤ coneSup
  have hpt : ∀ g : MatE d, sSup ((fun v => ⟪g, v⟫) '' psdSphere d) ≤ coneSup g := by
    intro g
    obtain ⟨v0, hv0⟩ := psdSphere_nonempty hd
    refine csSup_le ⟨_, v0, hv0, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact le_coneSup g ⟨hv.1, hv.2.le⟩
  unfold gaussWidth
  by_cases hint : Integrable (fun g => sSup ((fun v => ⟪g, v⟫) '' psdSphere d))
      (stdGaussian (MatE d))
  · exact (integral_mono hint integrable_coneSup hpt).trans hcone
  · rw [integral_undef hint]; exact hc.le

end EllipsoidFitting.TighterWindow
