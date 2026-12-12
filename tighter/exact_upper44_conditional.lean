import tighter.exact_upper_conditional
import tighter.exact_sparse
import tighter.gaussian_fit

/-!
# KS Proposition 3.1 (44) from ALPTJ Theorem 3.3 (conditional only on `ALPTJ33`)

KS (44) has two parts.
* `Q_I` part: RIP of the normalized Gram of the features on every `|I| ≤ C₀ d log d`, with constant
  `C (log d)^{3/2}/√d`. This is ALPTJ Thm 3.3 for the feature vectors `featVec`, at order
  `m' = ⌊C₀ d log d⌋`.
* `X_I` part: `‖X_I‖_op ≤ C √d log d`, i.e. `ColBound v I (C² d (log d)²)`. This is ALPTJ Thm 3.3 for
  the Gaussian points at order `d`, plus splitting `I` into blocks of size `≤ d`.

**Correction.** `KS44Good` in `tighter/exact_sparse.lean` uses `ColBound v I (C² d log d)`. That
bound fails with high probability: the top `C₀ d log d` of `d²` i.i.d. `χ²₁` values sum to about
`2 C₀ d log² d`. KS (44) is `‖X_I‖ ≤ C √d log d`. We therefore prove `KS44HypLog2`, which has the
correct constant `C² d (log d)²`.

Proved here, assuming only `ALPTJ33`:
* `colBound_of_rip`: RIP of order `d` of the points gives `ColBound` for every `I`, by splitting
  into blocks.
* `gramRIP_of_rip`: RIP of order `|I|` of the features gives `GramRIP` on `I`, through the
  restricted quadratic form and its spectral bound.
* `psi1_gaussLinear`: the `ψ₁` bound for Gaussian linear forms (`≤ 4`).
-/

open MeasureTheory ProbabilityTheory Real Matrix Filter Topology
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d m : ℕ}

/-! ## Deterministic: ColBound from RIP of the points -/

theorem dot_sum_smul (w : Fin m → ℝ) (v : Fin m → Fin d → ℝ) (z : Fin d → ℝ) :
    (∑ i, w i * (v i ⬝ᵥ z)) = ∑ k, (∑ i, w i * v i k) * z k := by
  simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

/-- One block: if `|J| ≤ d` (so `J`-supported vectors are `d`-sparse), RIP of order `d` with
constant `δ` gives `∑_{i∈J} (vᵢ·z)² ≤ (1+δ) d |z|²`. -/
theorem colBound_block {v : Fin m → Fin d → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hd : 0 < d)
    (h : RIPLe v d δ) {J : Finset (Fin m)} (hJ : J.card ≤ d) (z : Fin d → ℝ) :
    ∑ i ∈ J, (v i ⬝ᵥ z) ^ 2 ≤ (1 + δ) * d * (z ⬝ᵥ z) := by
  set w : Fin m → ℝ := fun i => if i ∈ J then v i ⬝ᵥ z else 0
  have hw2 : ∑ i, w i ^ 2 = ∑ i ∈ J, (v i ⬝ᵥ z) ^ 2 := by
    have : ∀ i, w i ^ 2 = if i ∈ J then (v i ⬝ᵥ z) ^ 2 else 0 := by
      intro i; by_cases hi : i ∈ J <;> simp [w, hi]
    simp_rw [this]; rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hsupp : (Finset.univ.filter fun i => w i ≠ 0).card ≤ d :=
    le_trans (Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w] at hi
      by_contra hni; exact hi (by simp [hni])) hJ
  have hR := (abs_le.mp (h w hsupp)).2
  set S := ∑ i, w i ^ 2
  set u : Fin d → ℝ := fun k => ∑ i, w i * v i k
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hu : u ⬝ᵥ u ≤ (1 + δ) * d * S := by
    have : (∑ k, (∑ i, w i * v i k) ^ 2) ≤ (1 + δ) * S * d := by
      rw [sub_le_iff_le_add, div_le_iff₀ hd'] at hR; nlinarith
    simp only [dotProduct, u, ← sq]; nlinarith
  -- `S = ∑ wᵢ (vᵢ·z) = u·z ≤ |u| |z|`
  have hS : S = u ⬝ᵥ z := by
    rw [show u ⬝ᵥ z = ∑ k, (∑ i, w i * v i k) * z k from rfl, ← dot_sum_smul]
    simp only [S, sq]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : i ∈ J <;> simp [w, hi]
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCS : S ^ 2 ≤ (u ⬝ᵥ u) * (z ⬝ᵥ z) := by
    rw [hS]
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u z
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u z
    simpa [dotProduct, sq] using h2
  have hzz : 0 ≤ z ⬝ᵥ z := by simpa using dotProduct_star_self_nonneg z
  rw [← hw2]
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · rw [← h0]; positivity
  · have : S ^ 2 ≤ (1 + δ) * d * S * (z ⬝ᵥ z) := by
      calc S ^ 2 ≤ (u ⬝ᵥ u) * (z ⬝ᵥ z) := hCS
        _ ≤ (1 + δ) * d * S * (z ⬝ᵥ z) := mul_le_mul_of_nonneg_right hu hzz
    nlinarith

/-- **ColBound from RIP of order `d`**, by splitting `I` into blocks of size `≤ d`. -/
theorem colBound_of_rip {v : Fin m → Fin d → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hd : 0 < d)
    (h : RIPLe v d δ) (I : Finset (Fin m)) :
    ColBound v I ((I.card / d + 1) * ((1 + δ) * d)) := by
  intro z
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hzz : 0 ≤ z ⬝ᵥ z := by simpa using dotProduct_star_self_nonneg z
  induction' hI : I.card using Nat.strong_induction_on with k ih generalizing I
  rw [← hI]
  by_cases hk : I.card ≤ d
  · have := colBound_block hδ hd h hk z
    have h1 : (1 : ℝ) ≤ I.card / d + 1 := by
      have : (0 : ℝ) ≤ I.card / d := by positivity
      linarith
    calc ∑ i ∈ I, (v i ⬝ᵥ z) ^ 2 ≤ (1 + δ) * d * (z ⬝ᵥ z) := this
      _ ≤ (I.card / d + 1) * ((1 + δ) * d) * (z ⬝ᵥ z) := by
          apply mul_le_mul_of_nonneg_right _ hzz
          nlinarith [show (0 : ℝ) ≤ (1 + δ) * d by positivity]
  · push Not at hk
    obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq (show d ≤ I.card by omega)
    have hlt : (I \ J).card < k := by
      rw [Finset.card_sdiff_of_subset hJI, hJ, ← hI]; omega
    have h1 := ih _ hlt (I \ J) rfl
    have h2 := colBound_block hδ hd h hJ.le z
    have hsplit : ∑ i ∈ I, (v i ⬝ᵥ z) ^ 2 =
        ∑ i ∈ J, (v i ⬝ᵥ z) ^ 2 + ∑ i ∈ I \ J, (v i ⬝ᵥ z) ^ 2 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hJI]
    have hcard : ((I \ J).card : ℝ) = I.card - d := by
      rw [Finset.card_sdiff_of_subset hJI, hJ]; push_cast [show d ≤ I.card by omega]; ring
    rw [hsplit]
    have e : ((I.card : ℝ) / d + 1) * ((1 + δ) * d) =
        (1 + δ) * d + (((I \ J).card : ℝ) / d + 1) * ((1 + δ) * d) := by
      rw [hcard]; field_simp; ring
    rw [e, add_mul]
    exact add_le_add h2 h1

/-! ## Deterministic: GramRIP from RIP of the features -/

theorem frobInner_features (hd : 0 < d) (v : Fin m → Fin d → ℝ) (i j : Fin m) :
    frobInner (features v i) (features v j) = (∑ k, featVec (v i) k * featVec (v j) k) / d := by
  have hsd : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs0 : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd)).ne'
  have hsum : ∑ k, featVec (v i) k * featVec (v j) k =
      frobInner (vecMulVec (v i) (v i) - 1) (vecMulVec (v j) (v j) - 1) := by
    rw [frobInner_eq_sum]
    exact sum_over_upIdx (fun a b => (vecMulVec (v i) (v i) - 1) a b *
      (vecMulVec (v j) (v j) - 1) a b)
  rw [hsum]
  simp only [features, feature]
  rw [frobInner_smul_left, frobInner_smul_right, ← mul_assoc, ← sq, inv_pow, hsd]
  field_simp

/-- Restricted quadratic forms bounded by `δ` give the restricted `ℓ²` bound `δ²`. -/
theorem restricted_sq_le {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm) {I : Finset (Fin m)}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hq : ∀ y : Fin m → ℝ, (∀ i, i ∉ I → y i = 0) → |y ⬝ᵥ (M *ᵥ y)| ≤ δ * (y ⬝ᵥ y))
    (y : Fin m → ℝ) (hy : ∀ i, i ∉ I → y i = 0) :
    ∑ j ∈ I, (M *ᵥ y) j ^ 2 ≤ δ ^ 2 * (y ⬝ᵥ y) := by
  classical
  set P : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j k => if j ∈ I ∧ k ∈ I then M j k else 0
  have hPs : P.IsSymm := by
    ext j k; simp only [P, transpose_apply, of_apply]
    by_cases hj : j ∈ I <;> by_cases hk : k ∈ I <;> simp [hj, hk, hM.apply]
  set ys : (Fin m → ℝ) → (Fin m → ℝ) := fun x i => if i ∈ I then x i else 0
  have hPx : ∀ x, x ⬝ᵥ (P *ᵥ x) = ys x ⬝ᵥ (M *ᵥ ys x) := by
    intro x
    simp only [dotProduct, mulVec, P, ys, of_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro k _
    by_cases hj : j ∈ I <;> by_cases hk : k ∈ I <;> simp [hj, hk]
  have hys : ∀ x, ys x ⬝ᵥ ys x ≤ x ⬝ᵥ x := by
    intro x; simp only [dotProduct, ys]
    exact Finset.sum_le_sum fun i _ => by by_cases hi : i ∈ I <;> simp [hi, mul_self_nonneg]
  have hQ : ∀ x : Fin m → ℝ, |x ⬝ᵥ (P *ᵥ x)| ≤ δ * (x ⬝ᵥ x) := by
    intro x
    rw [hPx]
    refine (hq (ys x) fun i hi => by simp [ys, hi]).trans ?_
    exact mul_le_mul_of_nonneg_left (hys x) hδ
  -- spectral bound `‖P y‖² ≤ δ² ‖y‖²`
  have hH := isHermitian_of_isSymm' hPs
  have hlam : ∀ i, |hH.eigenvalues i| ≤ δ := by
    intro i
    have h := hQ ⇑(hH.eigenvectorBasis i)
    rw [eigenvectorBasis_dot, ite_eq_left rfl, mul_one, ← qf_eigenvalue_eq_quad] at h
    exact h
  have hPy : P *ᵥ y = specMat hH hH.eigenvalues *ᵥ y :=
    congrArg (fun A => A *ᵥ y) (eq_specMat_eigenvalues hH)
  have hnorm : (P *ᵥ y) ⬝ᵥ (P *ᵥ y) ≤ δ ^ 2 * (y ⬝ᵥ y) := by
    rw [hPy]
    set U := eigU hH
    set w := Uᵀ *ᵥ y
    have hU := eigU_transpose_mul hH
    have e : specMat hH hH.eigenvalues *ᵥ y = U *ᵥ (diagonal hH.eigenvalues *ᵥ w) := by
      simp only [specMat, ← mulVec_mulVec, U, w]
    rw [e, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hU, one_mulVec,
      dotProduct_comm, ← sum_sq_eigU_mulVec hH y]
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := hlam i
    have : hH.eigenvalues i ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    simp only [w, U]
    nlinarith [sq_nonneg (((eigU hH)ᵀ *ᵥ y) i)]
  have hPyI : ∀ j ∈ I, (P *ᵥ y) j = (M *ᵥ y) j := by
    intro j hj
    simp only [mulVec, dotProduct, P, of_apply]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : k ∈ I <;> simp [hj, hk, hy k]
  calc ∑ j ∈ I, (M *ᵥ y) j ^ 2 = ∑ j ∈ I, (P *ᵥ y) j ^ 2 :=
        Finset.sum_congr rfl fun j hj => by rw [hPyI j hj]
    _ ≤ ∑ j, (P *ᵥ y) j ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    _ = (P *ᵥ y) ⬝ᵥ (P *ᵥ y) := by simp [dotProduct, sq]
    _ ≤ δ ^ 2 * (y ⬝ᵥ y) := hnorm

theorem quad_gram (hd : 0 < d) (v : Fin m → Fin d → ℝ) (y : Fin m → ℝ) :
    ∑ j, y j * gramApply v y j = (∑ k, (∑ i, y i * featVec (v i) k) ^ 2) / ((d * d : ℕ) : ℝ) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [gramApply, frobInner_features hd, sq, Finset.sum_mul_sum, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_div]
  conv_lhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  push_cast
  field_simp

/-- **GramRIP from RIP of order `|I|` of the features.** -/
theorem gramRIP_of_rip (hd : 0 < d) {v : Fin m → Fin d → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) {mm : ℕ}
    (h : RIPLe (fun i => featVec (v i)) mm δ) {I : Finset (Fin m)} (hI : I.card ≤ mm) :
    GramRIP v I δ := by
  intro y hy
  set M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i => gramApply v (Pi.single i 1) j - if j = i then 1 else 0
  have hgram : ∀ (y : Fin m → ℝ) j, gramApply v y j - y j = (M *ᵥ y) j := by
    intro y j
    simp only [M, mulVec, dotProduct, of_apply, gramApply, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro b _ hb; simp [Pi.single_apply, hb]
      · simp
    · simp
  have hMs : M.IsSymm := by
    ext j i; simp only [M, transpose_apply, of_apply, gramApply]
    rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
    · simp [frobInner_comm, eq_comm]
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : ∀ y : Fin m → ℝ, (∀ i, i ∉ I → y i = 0) → |y ⬝ᵥ (M *ᵥ y)| ≤ δ * (y ⬝ᵥ y) := by
    intro y hy
    have hsupp : (Finset.univ.filter fun i => y i ≠ 0).card ≤ mm :=
      le_trans (Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_contra hni; exact hi (hy i hni)) hI
    have hr := h y hsupp
    have e : y ⬝ᵥ (M *ᵥ y) = (∑ k, (∑ i, y i * featVec (v i) k) ^ 2) / ((d * d : ℕ) : ℝ) -
        ∑ i, y i ^ 2 := by
      have : y ⬝ᵥ (M *ᵥ y) = ∑ j, y j * gramApply v y j - ∑ j, y j ^ 2 := by
        simp only [dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [← hgram]; ring
      rw [this, quad_gram hd]
    rw [e]
    simpa [dotProduct, sq] using hr
  simp only [sqSum]
  have := restricted_sq_le hMs hδ hq y hy
  rw [show y ⬝ᵥ y = ∑ i, y i ^ 2 by simp [dotProduct, sq]] at this
  calc ∑ j ∈ I, (gramApply v y j - y j) ^ 2 = ∑ j ∈ I, (M *ᵥ y) j ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [hgram]
    _ ≤ δ ^ 2 * ∑ i, y i ^ 2 := this

end EllipsoidFitting.TighterWindow
