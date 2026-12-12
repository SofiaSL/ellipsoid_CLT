import Mathlib
import Ellipsoid.Library.definitions
import Ellipsoid.Library.tighter.barriers
import Ellipsoid.Library.tighter.chi_square_norm
import Ellipsoid.Library.tighter.gaussian_width_fit
import Ellipsoid.Library.tighter.gordon_minmax

/-! # The operator-norm tail `OpNormTail d` (proved, via A01's Gordon/Slepian comparison) -/

open MeasureTheory ProbabilityTheory Matrix WithLp Real
open scoped RealInnerProductSpace

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting Concentration

variable {d : ℕ}

theorem opBound_mono {S : Mat d} {r r' : ℝ} (h : OpBound S r) (hr : r ≤ r') : OpBound S r' :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hr (by
    simpa using dotProduct_star_self_nonneg x))

theorem dot_self_nonneg' (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simpa using dotProduct_star_self_nonneg x

theorem symm_bilin {S : Mat d} (hS : S.IsSymm) (x y : Fin d → ℝ) :
    x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq, dotProduct_comm]

theorem opBound_of_net {S : Mat d} (hS : S.IsSymm) {m : ℕ} (v : Fin m → Fin d → ℝ)
    (hv : ∀ j, v j ⬝ᵥ v j = 1) {ε c : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (hnet : ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 → ∃ j, (u - v j) ⬝ᵥ (u - v j) ≤ ε ^ 2)
    (hc : ∀ j, |v j ⬝ᵥ (S *ᵥ v j)| ≤ c) : OpBound S (c / (1 - 2 * ε)) := by
  have hH := isHermitian_of_isSymm hS
  set lam := hH.eigenvalues
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro x; simp [dotProduct]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |lam i|)
    Finset.univ_nonempty
  set L := |lam i₀|
  have hL0 : 0 ≤ L := abs_nonneg _
  -- `|xᵀ S x| ≤ L xᵀx`
  have hQ : ∀ x : Fin d → ℝ, |x ⬝ᵥ (S *ᵥ x)| ≤ L * (x ⬝ᵥ x) := by
    intro x
    have hSx : S *ᵥ x = specMat hH lam *ᵥ x :=
      congrArg (fun A => A *ᵥ x) (eq_specMat_eigenvalues hH)
    rw [hSx, quadForm_specMat, ← sum_sq_eigU_mulVec hH x, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_sq]
    exact mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (sq_nonneg _)
  -- the top eigenvector
  set u := ⇑(hH.eigenvectorBasis i₀)
  obtain ⟨e1, e2⟩ := eigenvalue_eq_quad hH i₀
  obtain ⟨j, hj⟩ := hnet u e2
  set w := v j
  set a := u - w
  set b := u + w
  have hab : u ⬝ᵥ (S *ᵥ u) - w ⬝ᵥ (S *ᵥ w) = a ⬝ᵥ (S *ᵥ b) := by
    simp only [a, b, mulVec_add, dotProduct_add, sub_dotProduct]
    rw [symm_bilin hS u w]; ring
  -- polarization with `μ = ε/2`
  set μ := ε / 2
  have hμ : 0 < μ := by positivity
  have hpol : 4 * μ * (a ⬝ᵥ (S *ᵥ b)) =
      (a + μ • b) ⬝ᵥ (S *ᵥ (a + μ • b)) - (a - μ • b) ⬝ᵥ (S *ᵥ (a - μ • b)) := by
    simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [symm_bilin hS b a]; ring
  have hnorm : (a + μ • b) ⬝ᵥ (a + μ • b) + (a - μ • b) ⬝ᵥ (a - μ • b) =
      2 * (a ⬝ᵥ a) + 2 * μ ^ 2 * (b ⬝ᵥ b) := by
    simp only [dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm b a]; ring
  have hbb : b ⬝ᵥ b ≤ 4 := by
    have h1 : a ⬝ᵥ a + b ⬝ᵥ b = 2 * (u ⬝ᵥ u) + 2 * (w ⬝ᵥ w) := by
      simp only [a, b, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]
      rw [dotProduct_comm w u]; ring
    rw [e2, hv j] at h1
    linarith [dot_self_nonneg' a]
  have hbil : |a ⬝ᵥ (S *ᵥ b)| ≤ 2 * ε * L := by
    have h1 := hQ (a + μ • b)
    have h2 := hQ (a - μ • b)
    have h3 : |4 * μ * (a ⬝ᵥ (S *ᵥ b))| ≤ L * (2 * (a ⬝ᵥ a) + 2 * μ ^ 2 * (b ⬝ᵥ b)) := by
      rw [hpol, ← hnorm, mul_add]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * μ)] at h3
    have h4 : L * (2 * (a ⬝ᵥ a) + 2 * μ ^ 2 * (b ⬝ᵥ b)) ≤ L * (2 * ε ^ 2 + 2 * μ ^ 2 * 4) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg μ]) hL0
    have h5 : L * (2 * ε ^ 2 + 2 * μ ^ 2 * 4) = 4 * μ * (2 * ε * L) := by simp only [μ]; ring
    have := h3.trans (h4.trans h5.le)
    exact le_of_mul_le_mul_left this (by positivity)
  have hLle : L ≤ c + 2 * ε * L := by
    have h0 : L = |u ⬝ᵥ (S *ᵥ u)| := by rw [← e1]
    have h1 : u ⬝ᵥ (S *ᵥ u) = w ⬝ᵥ (S *ᵥ w) + a ⬝ᵥ (S *ᵥ b) := by linarith
    calc L = |w ⬝ᵥ (S *ᵥ w) + a ⬝ᵥ (S *ᵥ b)| := by rw [h0, h1]
      _ ≤ |w ⬝ᵥ (S *ᵥ w)| + |a ⬝ᵥ (S *ᵥ b)| := abs_add_le _ _
      _ ≤ c + 2 * ε * L := add_le_add (hc j) hbil
  have hL : L ≤ c / (1 - 2 * ε) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  intro x
  exact (hQ x).trans (mul_le_mul_of_nonneg_right hL (dot_self_nonneg' x))

/-- A finite `ε`-net of the unit sphere (no cardinality bound needed). -/
theorem exists_net (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (v : Fin m → Fin d → ℝ), (∀ j, v j ⬝ᵥ v j = 1) ∧
      ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 → ∃ j, (u - v j) ⬝ᵥ (u - v j) ≤ ε ^ 2 := by
  have hK : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := isCompact_sphere 0 1
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact hK hε
  set T := htf.toFinset
  refine ⟨T.card, fun j => ofLp ((T.equivFin.symm j : EuclideanSpace ℝ (Fin d))), ?_, ?_⟩
  · intro j
    have hmem : ((T.equivFin.symm j : EuclideanSpace ℝ (Fin d))) ∈ t :=
      htf.mem_toFinset.mp (T.equivFin.symm j).2
    have h1 := hts hmem
    rw [mem_sphere_zero_iff_norm] at h1
    have h2 : ‖((T.equivFin.symm j : EuclideanSpace ℝ (Fin d)))‖ ^ 2 = 1 := by rw [h1]; norm_num
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
    simpa [dotProduct, sq] using h2
  · intro u hu
    have hu' : toLp 2 u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
      have : ∑ i, ‖(toLp 2 u) i‖ ^ 2 = 1 := by simpa [dotProduct, sq] using hu
      rw [this, Real.sqrt_one]
    obtain ⟨x, hxt, hx⟩ := Set.mem_iUnion₂.mp (hcov hu')
    set j := T.equivFin ⟨x, htf.mem_toFinset.mpr hxt⟩
    refine ⟨j, ?_⟩
    have hj : ((T.equivFin.symm j : EuclideanSpace ℝ (Fin d))) = x := by simp [j]
    show (u - ofLp ((T.equivFin.symm j : EuclideanSpace ℝ (Fin d)))) ⬝ᵥ
      (u - ofLp ((T.equivFin.symm j : EuclideanSpace ℝ (Fin d)))) ≤ ε ^ 2
    rw [hj]
    rw [Metric.mem_ball, EuclideanSpace.dist_eq] at hx
    have h0 : 0 ≤ ∑ i, dist ((toLp 2 u) i) (x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∑ i, dist ((toLp 2 u) i) (x i) ^ 2 < ε ^ 2 := by
      have := (Real.sqrt_lt' hε).mp hx; exact this
    have h2 : (u - ofLp x) ⬝ᵥ (u - ofLp x) = ∑ i, dist ((toLp 2 u) i) (x i) ^ 2 := by
      simp [dotProduct, Real.dist_eq, sq]
    rw [h2]; exact h1.le

/-- `vᵀ M(y) v` with `M(y) = toMat (embedMat y)`. -/
noncomputable def quadNet (v : Fin d → ℝ) (y : Fin (d * d) → ℝ) : ℝ :=
  v ⬝ᵥ (toMat (embedMat y) *ᵥ v)

theorem quadNet_eq (v : Fin d → ℝ) (y : Fin (d * d) → ℝ) :
    quadNet v y = ∑ k, v ((matIdx d) k).1 * v ((matIdx d) k).2 * y k := by
  rw [quadNet, quadForm_eq_sum]
  rw [← Fintype.sum_prod_type' (f := fun a b => toMat (embedMat y) a b * (v a * v b))]
  rw [← Equiv.sum_comp (matIdx d)]
  apply Finset.sum_congr rfl; intro k _
  simp [toMat, embedMat]; ring

theorem continuous_quadNet (v : Fin d → ℝ) : Continuous (quadNet v) := by
  have : quadNet v = fun y => ∑ k, v ((matIdx d) k).1 * v ((matIdx d) k).2 * y k :=
    funext (quadNet_eq v)
  rw [this]; fun_prop

/-- **Slepian on a net** (via `gordon_comparison`). -/
theorem net_comparison {m : ℕ} (v : Fin m → Fin d → ℝ) (hv : ∀ j, v j ⬝ᵥ v j = 1) {σ : ℝ}
    (hσ : σ ^ 2 = 1) (c : ℝ) :
    stdGaussianPi (d * d + 1)
        {w | ∃ j, c ≤ σ * quadNet (v j) (fun k => w (Fin.castSucc k)) + w (Fin.last _)} ≤
      stdGaussianPi d {h | ∃ j, c ≤ Real.sqrt 2 * (v j ⬝ᵥ h)} := by
  set A : Matrix (Unit × Fin m) (Fin d) ℝ := Matrix.of fun p i => Real.sqrt 2 * v p.2 i
  set B : Matrix (Unit × Fin m) (Fin (d * d + 1)) ℝ := Matrix.of fun p k =>
    Fin.lastCases 1 (fun k' => σ * (v p.2 ((matIdx d) k').1 * v p.2 ((matIdx d) k').2)) k
  have hAA : ∀ p q, (A * Aᵀ) p q = 2 * (v p.2 ⬝ᵥ v q.2) := by
    intro p q
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply, of_apply, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [show Real.sqrt 2 * v p.2 i * (Real.sqrt 2 * v q.2 i) =
      (Real.sqrt 2 * Real.sqrt 2) * (v p.2 i * v q.2 i) by ring, this]
  have hBB : ∀ p q, (B * Bᵀ) p q = (v p.2 ⬝ᵥ v q.2) ^ 2 + 1 := by
    intro p q
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, of_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, mul_one]
    congr 1
    rw [sq, dotProduct, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      ← Equiv.sum_comp (matIdx d)]
    apply Finset.sum_congr rfl; intro k _
    have : σ * σ = 1 := by nlinarith
    calc σ * (v p.2 ((matIdx d) k).1 * v p.2 ((matIdx d) k).2) *
          (σ * (v q.2 ((matIdx d) k).1 * v q.2 ((matIdx d) k).2))
        = (σ * σ) * (v p.2 ((matIdx d) k).1 * v q.2 ((matIdx d) k).1 *
            (v p.2 ((matIdx d) k).2 * v q.2 ((matIdx d) k).2)) := by ring
      _ = _ := by rw [this, one_mul]
  have hcmp := gordon_comparison A B
    (fun p => by rw [hAA, hBB, hv]; norm_num)
    (fun i j j' => by rw [hAA, hBB]; nlinarith [sq_nonneg (v j ⬝ᵥ v j' - 1)])
    (fun i i' j j' h => absurd (Subsingleton.elim i i') h)
    (fun _ => c)
  have hBw : ∀ w : Fin (d * d + 1) → ℝ, ∀ j : Fin m, (B *ᵥ w) ((), j) =
      σ * quadNet (v j) (fun k => w (Fin.castSucc k)) + w (Fin.last _) := by
    intro w j
    simp only [B, mulVec, dotProduct, of_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, one_mul]
    rw [quadNet_eq, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro k _; ring
  have hAh : ∀ h : Fin d → ℝ, ∀ j : Fin m, (A *ᵥ h) ((), j) = Real.sqrt 2 * (v j ⬝ᵥ h) := by
    intro h j
    simp only [A, mulVec, dotProduct, of_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  calc stdGaussianPi (d * d + 1)
        {w | ∃ j, c ≤ σ * quadNet (v j) (fun k => w (Fin.castSucc k)) + w (Fin.last _)}
      = stdGaussianPi (d * d + 1) {w | ∀ i : Unit, ∃ j : Fin m,
          (fun _ => c) (i, j) ≤ (B *ᵥ w) (i, j)} := by
        congr 1; ext w
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨j, hj⟩ i; exact ⟨j, by rw [hBw]; exact hj⟩
        · intro h
          obtain ⟨j, hj⟩ := h ()
          exact ⟨j, by rw [← hBw]; exact hj⟩
    _ ≤ stdGaussianPi d {h | ∀ i : Unit, ∃ j : Fin m,
          (fun _ => c) (i, j) ≤ (A *ᵥ h) (i, j)} := hcmp
    _ = stdGaussianPi d {h | ∃ j, c ≤ Real.sqrt 2 * (v j ⬝ᵥ h)} := by
        congr 1; ext h
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro h'
          obtain ⟨j, hj⟩ := h' ()
          exact ⟨j, by rw [← hAh]; exact hj⟩
        · rintro ⟨j, hj⟩ i; exact ⟨j, by rw [hAh]; exact hj⟩

theorem stdGaussianPi_map_init (n : ℕ) :
    (stdGaussianPi (n + 1)).map (fun w (k : Fin n) => w (Fin.castSucc k)) = stdGaussianPi n := by
  unfold stdGaussianPi
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) (Fin.last n)
  have hsnd : (fun w : Fin (n + 1) → ℝ => fun k : Fin n => w (Fin.castSucc k)) =
      Prod.snd ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n) := by
    funext w k; simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.init]
  rw [hsnd, ← Measure.map_map measurable_snd (MeasurableEquiv.measurable _), h.map_eq]
  simp

theorem gaussian_ball_tail {m : ℕ} (v : Fin m → Fin d → ℝ) (hv : ∀ j, v j ⬝ᵥ v j = 1) {t : ℝ}
    (ht : 0 ≤ t) :
    stdGaussianPi d {h | ∃ j, Real.sqrt 2 * (Real.sqrt d + t) ≤ Real.sqrt 2 * (v j ⬝ᵥ h)} ≤
      ENNReal.ofReal (exp (-(t ^ 2 / 2))) := by
  have hsub : {h : Fin d → ℝ | ∃ j, Real.sqrt 2 * (Real.sqrt d + t) ≤ Real.sqrt 2 * (v j ⬝ᵥ h)} ⊆
      {g | Real.sqrt d + t ≤ gNorm d g} := by
    rintro h ⟨j, hj⟩
    have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have h3 : Real.sqrt d + t ≤ v j ⬝ᵥ h := le_of_mul_le_mul_left hj h2
    have h4 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (v j) h
    have h5 : ∑ i, v j i ^ 2 = 1 := by simpa [dotProduct, sq] using hv j
    rw [h5, Real.sqrt_one, one_mul] at h4
    show Real.sqrt d + t ≤ Real.sqrt (chiSq d h)
    unfold chiSq
    exact h3.trans (by simpa [dotProduct] using h4)
  calc stdGaussianPi d _ ≤ stdGaussianPi d {g | Real.sqrt d + t ≤ gNorm d g} := measure_mono hsub
    _ = ENNReal.ofReal ((stdGaussianPi d).real {g | Real.sqrt d + t ≤ gNorm d g}) :=
        (ofReal_measureReal).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (gNorm_upper_tail d ht)

theorem euclidLip_last (n : ℕ) : EuclidLip (fun w : Fin (n + 1) → ℝ => w (Fin.last n)) 1 := by
  intro x y
  rw [one_mul]
  have : (x (Fin.last n) - y (Fin.last n)) ^ 2 ≤ ∑ i, (x i - y i) ^ 2 :=
    Finset.single_le_sum (f := fun i => (x i - y i) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ _)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt this

theorem integral_last (n : ℕ) : ∫ w, w (Fin.last n) ∂stdGaussianPi (n + 1) = 0 := by
  unfold stdGaussianPi
  rw [integral_eval, integral_id_gaussianReal]

theorem last_tail (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    stdGaussianPi (n + 1) {w | t ≤ |w (Fin.last n)|} ≤
      ENNReal.ofReal (2 * exp (-(2 * t ^ 2 / (π ^ 2 * 1 ^ 2)))) := by
  have := gaussian_concentration_lipschitz one_pos (euclidLip_last n) ht
  rw [integral_last, ] at this
  simpa using this

/-- One-sided net tail for `σ = ±1`. -/
theorem net_side_tail {m : ℕ} (v : Fin m → Fin d → ℝ) (hv : ∀ j, v j ⬝ᵥ v j = 1) {σ : ℝ}
    (hσ : σ ^ 2 = 1) {t t₀ : ℝ} (ht : 0 ≤ t) (ht₀ : 0 ≤ t₀) :
    stdGaussianPi (d * d)
        {y | ∃ j, Real.sqrt 2 * (Real.sqrt d + t) + t₀ ≤ σ * quadNet (v j) y} ≤
      ENNReal.ofReal (exp (-(t ^ 2 / 2))) +
        ENNReal.ofReal (2 * exp (-(2 * t₀ ^ 2 / (π ^ 2 * 1 ^ 2)))) := by
  set c := Real.sqrt 2 * (Real.sqrt d + t)
  set E := {y : Fin (d * d) → ℝ | ∃ j, c + t₀ ≤ σ * quadNet (v j) y}
  have hE : MeasurableSet E := by
    have : E = ⋃ j, {y | c + t₀ ≤ σ * quadNet (v j) y} := by ext y; simp [E]
    rw [this]
    exact MeasurableSet.iUnion fun j =>
      measurableSet_le measurable_const ((continuous_quadNet (v j)).const_mul σ).measurable
  have hinit : Measurable (fun w : Fin (d * d + 1) → ℝ => fun k : Fin (d * d) => w (Fin.castSucc k)) :=
    Measurable.of_eval fun k => measurable_pi_apply _
  rw [← stdGaussianPi_map_init, Measure.map_apply hinit hE]
  have hsub : (fun w : Fin (d * d + 1) → ℝ => fun k : Fin (d * d) => w (Fin.castSucc k)) ⁻¹' E ⊆
      {w | ∃ j, c ≤ σ * quadNet (v j) (fun k => w (Fin.castSucc k)) + w (Fin.last _)} ∪
        {w | t₀ ≤ |w (Fin.last _)|} := by
    rintro w ⟨j, hj⟩
    by_cases hz : t₀ ≤ |w (Fin.last _)|
    · exact Or.inr hz
    · left
      refine ⟨j, ?_⟩
      have : -t₀ < w (Fin.last _) := by
        have := neg_abs_le (w (Fin.last (d * d)))
        push Not at hz; linarith
      linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact (net_comparison v hv hσ c).trans (gaussian_ball_tail v hv ht)
  · exact last_tail (d * d) ht₀

end EllipsoidFitting.TighterWindow
