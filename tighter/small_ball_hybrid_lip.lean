import tighter.small_ball_hybrid_defs

/-!
# Hybrid small ball: Lipschitz bound of the deviation on the diagonal-energy ball (worker A10)

`abs_devH_sub_le`: for `R` symmetric with `frobRidge R ≤ 1` and seeds `x, y` with diagonal energy
`≤ ρ²`,
`|devH x − devH y| ≤ (2ρ + √n)/n · ‖x − y‖₂`.
-/

open MeasureTheory Matrix Finset

namespace EllipsoidFitting.TighterWindow.Hybrid.Lip

open EllipsoidFitting EllipsoidFitting.TighterWindow EllipsoidFitting.TighterWindow.Hybrid

variable {d n : ℕ}

theorem abs_sum_mul_le_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |∑ i ∈ s, f i * g i| ≤ √(∑ i ∈ s, f i ^ 2) * √(∑ i ∈ s, g i ^ 2) := by
  rw [abs_le]; constructor
  · have := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => -f i) g
    simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at this
    linarith
  · exact Real.sum_mul_le_sqrt_mul_sqrt s f g

theorem abs_dot_mulVec_le (R : SqMat d) (u v : Fin d → ℝ) :
    |u ⬝ᵥ (R *ᵥ v)| ≤ √(∑ k, ∑ l, R k l ^ 2) * (√(∑ k, u k ^ 2) * √(∑ l, v l ^ 2)) := by
  have e : u ⬝ᵥ (R *ᵥ v) = ∑ q : Fin d × Fin d, R q.1 q.2 * (u q.1 * v q.2) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  refine (abs_sum_mul_le_sqrt _ _ _).trans (le_of_eq ?_)
  have h1 : ∑ q : Fin d × Fin d, R q.1 q.2 ^ 2 = ∑ k, ∑ l, R k l ^ 2 := Fintype.sum_prod_type _
  have h2 : ∑ q : Fin d × Fin d, (u q.1 * v q.2) ^ 2 = (∑ k, u k ^ 2) * ∑ l, v l ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [h1, h2, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem dot_mulVec_comm {R : SqMat d} (hR : R.IsSymm) (u v : Fin d → ℝ) :
    u ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ (R *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR.eq, dotProduct_comm]

theorem quad_sub_quad {R : SqMat d} (hR : R.IsSymm) (g g' : Fin d → ℝ) :
    g ⬝ᵥ (R *ᵥ g) - g' ⬝ᵥ (R *ᵥ g') = (g - g') ⬝ᵥ (R *ᵥ (g + g')) := by
  rw [Matrix.mulVec_add, dotProduct_add, sub_dotProduct, sub_dotProduct,
    dot_mulVec_comm hR g' g]
  ring

theorem sum_sq_le_of_frobRidge (hd : 0 < d) {R : SqMat d} (hRf : frobRidge R ≤ 1) :
    ∑ k, ∑ l, R k l ^ 2 ≤ d := by
  unfold frobRidge at hRf
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : 0 ≤ ∑ k, ∑ l, R k l ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _
  rw [div_mul_eq_mul_div, div_le_one hd'] at hRf
  linarith

/-- Actual rows: `|⟨W(g),R⟩ − ⟨W(g'),R⟩| ≤ ‖g − g'‖ ‖g + g'‖`. -/
theorem abs_quadFeature_sub_le (hd : 0 < d) {R : SqMat d} (hR : R.IsSymm) (hRf : frobRidge R ≤ 1)
    (g g' : Fin d → ℝ) :
    |frobPair (quadFeature g) R - frobPair (quadFeature g') R| ≤
      √(∑ k, (g k - g' k) ^ 2) * √(∑ k, (g k + g' k) ^ 2) := by
  rw [frobPair_quadFeature, frobPair_quadFeature, ← mul_sub, sub_sub_sub_cancel_right,
    quad_sub_quad hR, abs_mul]
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have h1 := abs_dot_mulVec_le R (g - g') (g + g')
  have h2 : √(∑ k, ∑ l, R k l ^ 2) ≤ √(d : ℝ) := Real.sqrt_le_sqrt (sum_sq_le_of_frobRidge hd hRf)
  simp only [Pi.sub_apply, Pi.add_apply] at h1
  rw [abs_of_pos (inv_pos.mpr hsd)]
  have h3 : 0 ≤ √(∑ k, (g k - g' k) ^ 2) * √(∑ k, (g k + g' k) ^ 2) := by positivity
  calc (√(d : ℝ))⁻¹ * |(g - g') ⬝ᵥ (R *ᵥ (g + g'))|
      ≤ (√(d : ℝ))⁻¹ * (√(d : ℝ) * (√(∑ k, (g k - g' k) ^ 2) * √(∑ k, (g k + g' k) ^ 2))) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_right h2 h3)
    _ = _ := by field_simp

/-- The coefficient of the Gaussian row. -/
noncomputable def cG (R : SqMat d) (q : Fin d × Fin d) : ℝ :=
  Real.sqrt (2 / (d : ℝ)) * ((1 / 2 : ℝ) * (R q.1 q.2 + R q.2 q.1))

theorem frobPair_gaussMat (R : SqMat d) (X : Seed d) :
    frobPair (gaussMat d X) R = ∑ q, cG R q * X q := by
  simp only [frobPair_apply, gaussMat, seedMat, cG, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
  have h : ∀ i j, Real.sqrt (2 / (d : ℝ)) * ((1 / 2 : ℝ) * (X (i, j) + X (j, i))) * R i j =
      Real.sqrt (2 / (d : ℝ)) / 2 * X (i, j) * R i j +
        Real.sqrt (2 / (d : ℝ)) / 2 * X (j, i) * R i j := fun i j => by ring
  have h' : ∀ i j, Real.sqrt (2 / (d : ℝ)) * ((1 / 2 : ℝ) * (R i j + R j i)) * X (i, j) =
      Real.sqrt (2 / (d : ℝ)) / 2 * X (i, j) * R i j +
        Real.sqrt (2 / (d : ℝ)) / 2 * X (i, j) * R j i := fun i j => by ring
  simp only [h, h', Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]

theorem sum_cG_sq_le (R : SqMat d) : ∑ q, cG R q ^ 2 ≤ frobRidge R := by
  have h2 : (0 : ℝ) ≤ 2 / d := by positivity
  have e : ∀ q : Fin d × Fin d, cG R q ^ 2 = 2 / d * ((1 / 2 : ℝ) * (R q.1 q.2 + R q.2 q.1)) ^ 2 :=
    fun q => by unfold cG; rw [mul_pow, Real.sq_sqrt h2]
  rw [Finset.sum_congr rfl (fun q _ => e q), ← Finset.mul_sum, Fintype.sum_prod_type]
  unfold frobRidge
  apply mul_le_mul_of_nonneg_left _ h2
  have hle : ∀ k l, ((1 / 2 : ℝ) * (R k l + R l k)) ^ 2 ≤ (R k l ^ 2 + R l k ^ 2) / 2 := by
    intro k l; nlinarith [sq_nonneg (R k l - R l k)]
  calc ∑ k, ∑ l, ((1 / 2 : ℝ) * (R k l + R l k)) ^ 2
      ≤ ∑ k, ∑ l, (R k l ^ 2 + R l k ^ 2) / 2 :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hle k l
    _ = ∑ k, ∑ l, R k l ^ 2 := by
        simp only [add_div, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun k l => R l k ^ 2 / 2)]
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- Reference rows: `|⟨G(X),R⟩ − ⟨G(X'),R⟩| ≤ ‖X − X'‖`. -/
theorem abs_gaussMat_sub_le {R : SqMat d} (hRf : frobRidge R ≤ 1) (X X' : Seed d) :
    |frobPair (gaussMat d X) R - frobPair (gaussMat d X') R| ≤ √(∑ q, (X q - X' q) ^ 2) := by
  rw [frobPair_gaussMat, frobPair_gaussMat, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  refine (abs_sum_mul_le_sqrt _ _ _).trans ?_
  have : √(∑ q, cG R q ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact (sum_cG_sq_le R).trans hRf
  have h0 : 0 ≤ √(∑ q, (X q - X' q) ^ 2) := Real.sqrt_nonneg _
  nlinarith

theorem diag_le_sum (f : Fin d × Fin d → ℝ) (hf : ∀ q, 0 ≤ f q) :
    ∑ k, f (k, k) ≤ ∑ q, f q := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun k _ =>
    Finset.single_le_sum (f := fun l => f (k, l)) (fun l _ => hf (k, l)) (Finset.mem_univ k)

/-- Per-row bound valid for both row types. -/
theorem abs_rowFun_sub_le (hd : 0 < d) (b : Bool) {R : SqMat d} (hR : R.IsSymm)
    (hRf : frobRidge R ≤ 1) (c : ℝ) (X X' : Seed d) :
    |rowFun d b R c X - rowFun d b R c X'| ≤
      √(∑ k, (X (k, k) - X' (k, k)) ^ 2) * √(∑ k, (X (k, k) + X' (k, k)) ^ 2) +
        √(∑ q, (X q - X' q) ^ 2) := by
  have hab : |rowFun d b R c X - rowFun d b R c X'| ≤
      |frobPair (rowMap d b X) R - frobPair (rowMap d b X') R| := by
    unfold rowFun
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
    rw [show c - frobPair (rowMap d b X) R - (c - frobPair (rowMap d b X') R) =
      -(frobPair (rowMap d b X) R - frobPair (rowMap d b X') R) by ring, abs_neg]
  refine hab.trans ?_
  have hA : 0 ≤ √(∑ k, (X (k, k) - X' (k, k)) ^ 2) * √(∑ k, (X (k, k) + X' (k, k)) ^ 2) := by
    positivity
  have hB : 0 ≤ √(∑ q, (X q - X' q) ^ 2) := Real.sqrt_nonneg _
  cases b
  · simp only [rowMap, Bool.false_eq_true, ite_false]
    linarith [abs_gaussMat_sub_le hRf X X']
  · simp only [rowMap, ite_true]
    have := abs_quadFeature_sub_le hd hR hRf (diagSeed X) (diagSeed X')
    simp only [diagSeed] at this
    linarith

/-- **Lipschitz bound of the deviation on the diagonal-energy ball.** -/
theorem abs_devH_sub_le (hd : 0 < d) (p : Fin n → Bool) (i : Fin n) {R : SqMat d}
    (hR : R.IsSymm) (hRf : frobRidge R ≤ 1) (c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {x y : Fin n → Seed d} (hx : diagEnergy x ≤ ρ ^ 2) (hy : diagEnergy y ≤ ρ ^ 2) :
    |devH p i R c x - devH p i R c y| ≤
      (2 * ρ + √(n : ℝ)) / n * √(∑ j, ∑ q, (x j q - y j q) ^ 2) := by
  set D := √(∑ j, ∑ q, (x j q - y j q) ^ 2)
  set A : Fin n → ℝ := fun j =>
    √(∑ k, (x j (k, k) - y j (k, k)) ^ 2) * √(∑ k, (x j (k, k) + y j (k, k)) ^ 2)
  set B : Fin n → ℝ := fun j => √(∑ q, (x j q - y j q) ^ 2)
  have hA0 : ∀ j, 0 ≤ A j := fun j => by positivity
  have hB0 : ∀ j, 0 ≤ B j := fun j => Real.sqrt_nonneg _
  -- the difference
  have e : devH p i R c x - devH p i R c y = (1 / (n : ℝ)) *
      ∑ j ∈ Finset.univ.erase i, (rowFun d (p j) R c (y j) - rowFun d (p j) R c (x j)) := by
    unfold devH
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : |∑ j ∈ Finset.univ.erase i,
      (rowFun d (p j) R c (y j) - rowFun d (p j) R c (x j))| ≤ ∑ j, (A j + B j) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _)
        fun j _ _ => add_nonneg (hA0 j) (hB0 j))
    rw [abs_sub_comm]
    exact abs_rowFun_sub_le hd (p j) hR hRf c (x j) (y j)
  -- the `A` part
  have hdiag : ∑ j, ∑ k, (x j (k, k) - y j (k, k)) ^ 2 ≤ ∑ j, ∑ q, (x j q - y j q) ^ 2 :=
    Finset.sum_le_sum fun j _ => diag_le_sum (fun q => (x j q - y j q) ^ 2) fun _ => sq_nonneg _
  have hplus : ∑ j, ∑ k, (x j (k, k) + y j (k, k)) ^ 2 ≤ (2 * ρ) ^ 2 := by
    have : ∀ j k, (x j (k, k) + y j (k, k)) ^ 2 ≤ 2 * (x j (k, k) ^ 2 + y j (k, k) ^ 2) :=
      fun j k => by nlinarith [sq_nonneg (x j (k, k) - y j (k, k))]
    calc ∑ j, ∑ k, (x j (k, k) + y j (k, k)) ^ 2
        ≤ ∑ j, ∑ k, 2 * (x j (k, k) ^ 2 + y j (k, k) ^ 2) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => this j k
      _ = 2 * (diagEnergy x + diagEnergy y) := by
          unfold diagEnergy
          simp only [← Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ (2 * ρ) ^ 2 := by nlinarith
  have hAsum : ∑ j, A j ≤ D * (2 * ρ) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    have e1 : ∀ j, (√(∑ k, (x j (k, k) - y j (k, k)) ^ 2)) ^ 2 =
        ∑ k, (x j (k, k) - y j (k, k)) ^ 2 := fun j =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have e2 : ∀ j, (√(∑ k, (x j (k, k) + y j (k, k)) ^ 2)) ^ 2 =
        ∑ k, (x j (k, k) + y j (k, k)) ^ 2 := fun j =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp only [e1, e2]
    gcongr
    · exact Real.sqrt_le_sqrt hdiag
    · rw [Real.sqrt_le_left (by positivity)]; exact hplus
  -- the `B` part
  have hBsum : ∑ j, B j ≤ √(n : ℝ) * D := by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n => (1 : ℝ)) B
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at this
    refine this.trans (le_of_eq ?_)
    congr 2
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  calc 1 / (n : ℝ) * |∑ j ∈ Finset.univ.erase i,
        (rowFun d (p j) R c (y j) - rowFun d (p j) R c (x j))|
      ≤ 1 / (n : ℝ) * (D * (2 * ρ) + √(n : ℝ) * D) := by
        gcongr
        rw [Finset.sum_add_distrib] at hsum
        linarith
    _ = (2 * ρ + √(n : ℝ)) / n * D := by ring

end EllipsoidFitting.TighterWindow.Hybrid.Lip
