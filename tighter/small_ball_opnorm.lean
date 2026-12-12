import tighter.quadratic_form_matrix
import linalg.psd

/-!
# Operator norm of a signed Gaussian covariance deviation

For `G : Fin n → Fin d → ℝ` with i.i.d. standard Gaussian rows and weights `|sᵢ| ≤ 1`, the matrix
`M(G) = ∑ᵢ sᵢ (Gᵢ Gᵢᵀ - I)` satisfies `QFBound M(G) (r G)` for a measurable `r ≥ 0` with
`E r ≤ 200 (√(n d) + d)` (`exists_qfBound_signedCov`).

Proof: a `1/4`-net of the unit sphere of size `≤ 9^d` (volumetric argument), the net comparison
`|xᵀ M x| ≤ 3 max_net |yᵀ M y|`, the weighted chi-square MGF of each net direction, and a
log-sum-exp bound with Jensen for `log`.
-/

open MeasureTheory ProbabilityTheory Real Matrix

namespace EllipsoidFitting.TighterWindow

/-! ## Volumetric net of the unit sphere -/

/-- A `1/4`-separated finite subset of the unit sphere. -/
def IsSepSphere {d : ℕ} (T : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ x ∈ T, ‖x‖ = 1) ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (1 / 4 : ℝ) ≤ dist x y

theorem card_le_of_isSepSphere {d : ℕ} (hd : 0 < d) {T : Finset (EuclideanSpace ℝ (Fin d))}
    (hT : IsSepSphere T) : T.card ≤ 9 ^ d := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hdisj : (T : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun x => Metric.ball x (1 / 8 : ℝ)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have h1 := hT.2 x hx y hy hxy
    rw [Metric.mem_ball] at hzx hzy
    have := dist_triangle x z y
    rw [dist_comm x z] at this
    linarith
  have hsub : (⋃ x ∈ T, Metric.ball x (1 / 8 : ℝ)) ⊆ Metric.ball 0 (9 / 8) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨x, hx, hz⟩ := hz
    rw [Metric.mem_ball] at hz ⊢
    have := dist_triangle z x 0
    rw [dist_zero_right x, hT.1 x hx] at this
    linarith
  have h1 := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at h1
  simp only [Measure.addHaar_ball μ _ (by norm_num : (0 : ℝ) ≤ 1 / 8),
    Measure.addHaar_ball μ _ (by norm_num : (0 : ℝ) ≤ 9 / 8), finrank_euclideanSpace_fin,
    Finset.sum_const, nsmul_eq_mul] at h1
  have hB0 : μ (Metric.ball 0 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
  have hBt : μ (Metric.ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at h1
  have h2 := (ENNReal.mul_le_mul_iff_left hB0 hBt).mp h1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have : (T.card : ℝ) ≤ 9 ^ d := by
    have e : ((9 : ℝ) / 8) ^ d = 9 ^ d * (1 / 8) ^ d := by rw [← mul_pow]; norm_num
    rw [e] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  exact_mod_cast this

theorem exists_sphere_net {d : ℕ} (hd : 0 < d) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin d)), T.card ≤ 9 ^ d ∧ (∀ x ∈ T, ‖x‖ = 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 → ∃ y ∈ T, dist x y < 1 / 4 := by
  classical
  let P : ℕ → Prop := fun k => ∃ T : Finset (EuclideanSpace ℝ (Fin d)), IsSepSphere T ∧ T.card = k
  have hP0 : P 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨T, hT, hTk⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (9 ^ d)) hP0
  refine ⟨T, card_le_of_isSepSphere hd hT, hT.1, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hxT : x ∉ T := fun h => by have := hcon x h; simp at this; norm_num at this
  have hT' : IsSepSphere (insert x T) := by
    refine ⟨fun z hz => ?_, fun a ha b hb hab => ?_⟩
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · exact hT.1 z hz
    · rcases Finset.mem_insert.mp ha with hax | haT <;>
        rcases Finset.mem_insert.mp hb with hbx | hbT
      · exact absurd (hax.trans hbx.symm) hab
      · rw [hax]; exact hcon b hbT
      · rw [hbx, dist_comm]; exact hcon a haT
      · exact hT.2 a haT b hbT hab
  have := Nat.le_findGreatest (P := P) (card_le_of_isSepSphere hd hT') ⟨_, hT', rfl⟩
  rw [Finset.card_insert_of_notMem hxT, ← hTk] at this
  omega

theorem ofLp_dot_self {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- A `1/4`-net (in the Euclidean distance) of the unit sphere of `Fin d → ℝ`, of size `≤ 9^d`. -/
theorem exists_dot_net {d : ℕ} (hd : 0 < d) :
    ∃ N : Finset (Fin d → ℝ), N.card ≤ 9 ^ d ∧ (∀ y ∈ N, y ⬝ᵥ y = 1) ∧
      ∀ x : Fin d → ℝ, x ⬝ᵥ x = 1 → ∃ y ∈ N, (x - y) ⬝ᵥ (x - y) ≤ 1 / 16 := by
  classical
  obtain ⟨T, hcard, hT1, hT⟩ := exists_sphere_net hd
  refine ⟨T.image (fun v => v.ofLp), Finset.card_image_le.trans hcard, ?_, ?_⟩
  · intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    rw [ofLp_dot_self, hT1 v hv]; norm_num
  · intro x hx
    set v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hv : ‖v‖ = 1 := by
      have h := ofLp_dot_self v
      have hx' : v.ofLp ⬝ᵥ v.ofLp = 1 := hx
      rw [hx'] at h
      have := norm_nonneg v
      nlinarith
    obtain ⟨y, hy, hxy⟩ := hT v hv
    refine ⟨y.ofLp, Finset.mem_image_of_mem _ hy, ?_⟩
    have h := ofLp_dot_self (v - y)
    rw [← dist_eq_norm] at h
    have e : (v - y).ofLp = x - y.ofLp := rfl
    rw [e] at h
    rw [h]
    have := dist_nonneg (x := v) (y := y)
    nlinarith

/-! ## Net comparison -/

theorem qf_of_unit {d : ℕ} {M : Mat d} (hM : M.IsSymm) {r : ℝ}
    (h : ∀ v : Fin d → ℝ, v ⬝ᵥ v = 1 → |v ⬝ᵥ (M *ᵥ v)| ≤ r) : QFBound M r := by
  refine ⟨hM, fun x => ?_⟩
  rcases (dot_self_nonneg x).eq_or_lt with h0 | hpos
  · have : x = 0 := dotProduct_self_eq_zero.mp h0.symm
    subst this; simp
  · set c := x ⬝ᵥ x
    have hv : ((√c)⁻¹ • x) ⬝ᵥ ((√c)⁻¹ • x) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have := h _ hv
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_inv, Real.mul_self_sqrt hpos.le, abs_mul, abs_inv, abs_of_pos hpos,
      inv_mul_le_iff₀ hpos] at this
    linarith

theorem qfBound_crude {d : ℕ} {M : Mat d} (hM : M.IsSymm) : QFBound M (∑ i, ∑ j, |M i j|) := by
  refine ⟨hM, fun x => ?_⟩
  have hq : x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, x i * M i j * x j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsq : ∀ i, x i * x i ≤ x ⬝ᵥ x := fun i =>
    Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg (x i))
      (Finset.mem_univ i)
  rw [hq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hab : |x i| * |x j| ≤ x ⬝ᵥ x := by
    have := hsq i; have := hsq j
    nlinarith [sq_abs (x i), sq_abs (x j), sq_nonneg (|x i| - |x j|)]
  rw [abs_mul, abs_mul]
  calc |x i| * |M i j| * |x j| = |M i j| * (|x i| * |x j|) := by ring
    _ ≤ |M i j| * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left hab (abs_nonneg _)

/-- **Net comparison.** If `|yᵀ M y| ≤ m` on a `1/4`-net of the unit sphere, then
`QFBound M (3 m)`. -/
theorem qfBound_of_net {d : ℕ} {M : Mat d} (hM : M.IsSymm) {N : Finset (Fin d → ℝ)}
    (hN1 : ∀ y ∈ N, y ⬝ᵥ y = 1)
    (hN : ∀ x : Fin d → ℝ, x ⬝ᵥ x = 1 → ∃ y ∈ N, (x - y) ⬝ᵥ (x - y) ≤ 1 / 16)
    {m : ℝ} (hm : 0 ≤ m) (hNm : ∀ y ∈ N, |y ⬝ᵥ (M *ᵥ y)| ≤ m) : QFBound M (3 * m) := by
  set S := {r : ℝ | 0 ≤ r ∧ QFBound M r}
  have hSne : S.Nonempty :=
    ⟨_, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _, qfBound_crude hM⟩
  have hSbdd : BddBelow S := ⟨0, fun r hr => hr.1⟩
  set ρ := sInf S
  have hρ0 : 0 ≤ ρ := le_csInf hSne fun r hr => hr.1
  have hρ : QFBound M ρ := by
    refine ⟨hM, fun x => ?_⟩
    rcases (dot_self_nonneg x).eq_or_lt with h0 | hpos
    · obtain ⟨r, hr⟩ := hSne
      have := hr.2.2 x; rw [← h0, mul_zero] at this; rw [← h0, mul_zero]; exact this
    · rw [← div_le_iff₀ hpos]
      exact le_csInf hSne fun r hr => by rw [div_le_iff₀ hpos]; exact hr.2.2 x
  have hkey : QFBound M (m + 5 / 8 * ρ) := by
    apply qf_of_unit hM
    intro v hv
    obtain ⟨y, hyN, hvy⟩ := hN v hv
    have hy := hN1 y hyN
    have hqy := hNm y hyN
    set p : Fin d → ℝ := (5 / 2 : ℝ) • v - (3 / 2 : ℝ) • y
    set q : Fin d → ℝ := (3 / 2 : ℝ) • v - (5 / 2 : ℝ) • y
    have hc : y ⬝ᵥ v = v ⬝ᵥ y := dotProduct_comm y v
    have e1 : v ⬝ᵥ (M *ᵥ v) - y ⬝ᵥ (M *ᵥ y) =
        (p ⬝ᵥ (M *ᵥ p) - q ⬝ᵥ (M *ᵥ q)) / 4 := by
      simp only [p, q, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul]
      ring
    have e2 : p ⬝ᵥ p + q ⬝ᵥ q = 17 - 15 * (v ⬝ᵥ y) := by
      simp only [p, q, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      rw [hc, hv, hy]; ring
    have e3 : (v - y) ⬝ᵥ (v - y) = 2 - 2 * (v ⬝ᵥ y) := by
      simp only [dotProduct_sub, sub_dotProduct]
      rw [hc, hv, hy]; ring
    have hp := hρ.2 p
    have hq := hρ.2 q
    have hvy' : 31 / 32 ≤ v ⬝ᵥ y := by linarith
    have hpq : |v ⬝ᵥ (M *ᵥ v) - y ⬝ᵥ (M *ᵥ y)| ≤ ρ * (p ⬝ᵥ p + q ⬝ᵥ q) / 4 := by
      rw [e1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      gcongr
      calc |p ⬝ᵥ (M *ᵥ p) - q ⬝ᵥ (M *ᵥ q)| ≤ |p ⬝ᵥ (M *ᵥ p)| + |q ⬝ᵥ (M *ᵥ q)| := abs_sub _ _
        _ ≤ ρ * (p ⬝ᵥ p) + ρ * (q ⬝ᵥ q) := add_le_add hp hq
        _ = ρ * (p ⬝ᵥ p + q ⬝ᵥ q) := by ring
    rw [e2] at hpq
    have h3 : ρ * (17 - 15 * (v ⬝ᵥ y)) ≤ ρ * (17 - 15 * (31 / 32)) :=
      mul_le_mul_of_nonneg_left (by linarith) hρ0
    have h4 := abs_sub_abs_le_abs_sub (v ⬝ᵥ (M *ᵥ v)) (y ⬝ᵥ (M *ᵥ y))
    linarith
  have hle : ρ ≤ m + 5 / 8 * ρ := csInf_le hSbdd ⟨by positivity, hkey⟩
  exact hρ.mono (by linarith)

/-! ## The MGF of one net direction -/

theorem dot_sq_mgf {d : ℕ} (y : Fin d → ℝ) (hy : y ⬝ᵥ y = 1) {u : ℝ} (hu : |u| ≤ 1 / 4) :
    Integrable (fun g : Fin d → ℝ => Real.exp (u * ((g ⬝ᵥ y) ^ 2 - 1))) (stdGaussianPi d) ∧
      ∫ g, Real.exp (u * ((g ⬝ᵥ y) ^ 2 - 1)) ∂stdGaussianPi d ≤ Real.exp (2 * u ^ 2) := by
  set A : Matrix (Fin d) (Fin d) ℝ := vecMulVec y y with hAdef
  have hA : A.IsHermitian := isHermitian_of_isSymm' (by
    unfold Matrix.IsSymm; exact transpose_vecMulVec y y)
  have hF : ∀ g : Fin d → ℝ, g ⬝ᵥ (A *ᵥ g) - A.trace = (g ⬝ᵥ y) ^ 2 - 1 := by
    intro g
    rw [hAdef, vecMulVec_mulVec, trace_vecMulVec, hy]
    simp [dotProduct_comm g y, sq]
  have hmeas : Measurable fun g : Fin d → ℝ => g ⬝ᵥ (A *ᵥ g) - A.trace := by
    simp only [dotProduct, mulVec]; fun_prop
  have hlaw : IdentDistrib (fun g : Fin d → ℝ => g ⬝ᵥ (A *ᵥ g) - A.trace)
      (weightedChiSq hA.eigenvalues) (stdGaussianPi d) (stdGaussianPi d) := by
    refine ⟨hmeas.aemeasurable, (measurable_weightedChiSq _).aemeasurable, ?_⟩
    ext S hS
    rw [Measure.map_apply hmeas hS, Measure.map_apply (measurable_weightedChiSq _) hS]
    exact quadForm_sub_trace_law hA hS
  have hsum : ∑ j, hA.eigenvalues j ^ 2 = 1 := by
    rw [← frobInner_self_eq_sum_eigenvalues_sq (A := A) hA, frobInner_eq_sum]
    have : ∑ i, ∑ j, A i j * A i j = (y ⬝ᵥ y) * (y ⬝ᵥ y) := by
      simp only [dotProduct, Finset.sum_mul_sum, hAdef, vecMulVec_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, hy]; norm_num
  have hlam : ∀ j, |hA.eigenvalues j| ≤ 1 := fun j => by
    have : hA.eigenvalues j ^ 2 ≤ 1 := hsum ▸ Finset.single_le_sum
      (f := fun i => hA.eigenvalues i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    exact (sq_le_one_iff_abs_le_one _).mp this
  have hul : ∀ j, u * hA.eigenvalues j ≤ 1 / 4 := fun j => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    nlinarith [abs_nonneg u, abs_nonneg (hA.eigenvalues j), hlam j]
  have hcomp := hlaw.comp (u := fun z => Real.exp (u * z)) (by fun_prop)
  have e1 : (fun z => Real.exp (u * z)) ∘ (fun g : Fin d → ℝ => g ⬝ᵥ (A *ᵥ g) - A.trace) =
      fun g => Real.exp (u * ((g ⬝ᵥ y) ^ 2 - 1)) := by
    funext g; simp only [Function.comp, hF]
  rw [e1] at hcomp
  refine ⟨hcomp.integrable_iff.mpr ?_, ?_⟩
  · exact integrable_exp_mul_weightedChiSq _ (fun j => by linarith [hul j])
  · rw [hcomp.integral_eq]
    have := mgf_weightedChiSq_le hA.eigenvalues (t := u) (m := 1 / 4) (by norm_num) (by norm_num)
      hul
    rw [hsum] at this
    refine le_trans (le_of_eq rfl) (this.trans (le_of_eq ?_))
    congr 1; ring

/-! ## The signed covariance deviation -/

/-- `M(G) = ∑ᵢ sᵢ (Gᵢ Gᵢᵀ - I)`. -/
noncomputable def signedCov {d n : ℕ} (s : Fin n → ℝ) (G : Fin n → Fin d → ℝ) : Mat d :=
  ∑ i, s i • (vecMulVec (G i) (G i) - 1)

theorem signedCov_isSymm {d n : ℕ} (s : Fin n → ℝ) (G : Fin n → Fin d → ℝ) :
    (signedCov s G).IsSymm := by
  unfold signedCov Matrix.IsSymm
  simp [Matrix.transpose_sum, transpose_sub, transpose_smul, transpose_vecMulVec, transpose_one]

theorem quad_signedCov {d n : ℕ} (s : Fin n → ℝ) (G : Fin n → Fin d → ℝ) (y : Fin d → ℝ) :
    y ⬝ᵥ (signedCov s G *ᵥ y) = ∑ i, s i * ((G i ⬝ᵥ y) ^ 2 - y ⬝ᵥ y) := by
  unfold signedCov
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_sub]
  simp [dotProduct_comm y (G i), sq]

theorem measurable_quad_signedCov {d n : ℕ} (s : Fin n → ℝ) (y : Fin d → ℝ) :
    Measurable fun G : Fin n → Fin d → ℝ => y ⬝ᵥ (signedCov s G *ᵥ y) := by
  simp_rw [quad_signedCov]
  simp only [dotProduct]
  fun_prop

theorem mgf_quad_signedCov {d n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, |s i| ≤ 1) (y : Fin d → ℝ)
    (hy : y ⬝ᵥ y = 1) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    Integrable (fun G => Real.exp (t * (y ⬝ᵥ (signedCov s G *ᵥ y))))
        (Measure.pi fun _ : Fin n => stdGaussianPi d) ∧
      ∫ G, Real.exp (t * (y ⬝ᵥ (signedCov s G *ᵥ y)))
          ∂(Measure.pi fun _ : Fin n => stdGaussianPi d) ≤ Real.exp (2 * n * t ^ 2) := by
  have e : (fun G : Fin n → Fin d → ℝ => Real.exp (t * (y ⬝ᵥ (signedCov s G *ᵥ y)))) =
      fun G => ∏ i, Real.exp ((t * s i) * ((G i ⬝ᵥ y) ^ 2 - 1)) := by
    funext G
    rw [quad_signedCov, hy, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; ring
  have hf : ∀ i, |t * s i| ≤ 1 / 4 := fun i => by
    rw [abs_mul]
    nlinarith [abs_nonneg t, abs_nonneg (s i), hs i]
  set f : Fin n → (Fin d → ℝ) → ℝ := fun i g => Real.exp ((t * s i) * ((g ⬝ᵥ y) ^ 2 - 1))
    with hfdef
  rw [e]
  refine ⟨Integrable.fintype_prod (f := f) (fun i => (dot_sq_mgf y hy (hf i)).1), ?_⟩
  rw [integral_fintype_prod_eq_prod f]
  calc ∏ i, ∫ g, Real.exp ((t * s i) * ((g ⬝ᵥ y) ^ 2 - 1)) ∂stdGaussianPi d
      ≤ ∏ _i : Fin n, Real.exp (2 * t ^ 2) := by
        refine Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun g => (Real.exp_pos _).le)
          fun i _ => (dot_sq_mgf y hy (hf i)).2.trans ?_
        rw [Real.exp_le_exp]
        have : s i ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (hs i)
        have := sq_nonneg t
        nlinarith
    _ = Real.exp (2 * n * t ^ 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1; ring

/-! ## Jensen for `log (1 + ·)` -/

theorem integral_log_one_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {X : α → ℝ} (hXm : Measurable X) (hX0 : ∀ a, 0 ≤ X a)
    (hX : Integrable X μ) :
    Integrable (fun a => Real.log (1 + X a)) μ ∧
      ∫ a, Real.log (1 + X a) ∂μ ≤ Real.log (1 + ∫ a, X a ∂μ) := by
  have hlog0 : ∀ a, 0 ≤ Real.log (1 + X a) := fun a => Real.log_nonneg (by linarith [hX0 a])
  have hlogle : ∀ a, Real.log (1 + X a) ≤ X a := fun a => by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + X a by linarith [hX0 a])]
  have hint : Integrable (fun a => Real.log (1 + X a)) μ := by
    refine hX.mono' ?_ (Filter.Eventually.of_forall fun a => ?_)
    · exact (Real.measurable_log.comp (measurable_const.add hXm)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hlog0 a)]; exact hlogle a
  refine ⟨hint, ?_⟩
  set m := 1 + ∫ a, X a ∂μ with hmdef
  have hm : 0 < m := by have := integral_nonneg (μ := μ) (fun a => hX0 a); linarith
  have hpt : ∀ a, Real.log (1 + X a) ≤ (Real.log m - 1 + 1 / m) + X a / m := fun a => by
    have hpos : 0 < (1 + X a) / m := div_pos (by linarith [hX0 a]) hm
    have h := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by linarith [hX0 a]) hm.ne'] at h
    have : (1 + X a) / m = 1 / m + X a / m := by ring
    linarith
  calc ∫ a, Real.log (1 + X a) ∂μ ≤ ∫ a, ((Real.log m - 1 + 1 / m) + X a / m) ∂μ :=
        integral_mono hint ((integrable_const _).add (hX.div_const m)) hpt
    _ = (Real.log m - 1 + 1 / m) + (∫ a, X a ∂μ) / m := by
        rw [integral_add (integrable_const _) (hX.div_const m), integral_const, integral_div]
        simp
    _ = Real.log m := by
        have : ∫ a, X a ∂μ = m - 1 := by rw [hmdef]; ring
        rw [this]; field_simp; ring

/-! ## Main bound -/

theorem signedCov_bound_aux {d n : ℕ} (hd : 0 < d) (s : Fin n → ℝ) (hs : ∀ i, |s i| ≤ 1)
    {l : ℝ} (hl0 : 0 < l) (hl : l ≤ 1 / 4) :
    ∃ r : (Fin n → Fin d → ℝ) → ℝ, Measurable r ∧ (∀ G, 0 ≤ r G) ∧
      (∀ G, QFBound (signedCov s G) (r G)) ∧
      Integrable r (Measure.pi fun _ : Fin n => stdGaussianPi d) ∧
      ∫ G, r G ∂(Measure.pi fun _ : Fin n => stdGaussianPi d) ≤
        3 * (10 * d + 2 * n * l ^ 2) / l := by
  obtain ⟨N, hcard, hN1, hN⟩ := exists_dot_net hd
  set μ := Measure.pi fun _ : Fin n => stdGaussianPi d
  set Z : (Fin d → ℝ) → (Fin n → Fin d → ℝ) → ℝ := fun y G => y ⬝ᵥ (signedCov s G *ᵥ y)
  set Y : (Fin n → Fin d → ℝ) → ℝ :=
    fun G => ∑ y ∈ N, (Real.exp (l * Z y G) + Real.exp ((-l) * Z y G))
  have hZm : ∀ y, Measurable (Z y) := fun y => measurable_quad_signedCov s y
  have hYm : Measurable Y := Finset.measurable_sum _ fun y _ =>
    ((measurable_const.mul (hZm y)).exp).add ((measurable_const.mul (hZm y)).exp)
  have hY0 : ∀ G, 0 ≤ Y G := fun G =>
    Finset.sum_nonneg fun y _ => by positivity
  have hl' : |l| ≤ 1 / 4 := by rw [abs_of_pos hl0]; exact hl
  have hnl' : |-l| ≤ 1 / 4 := by rw [abs_neg, abs_of_pos hl0]; exact hl
  have hYi : Integrable Y μ := integrable_finsetSum _ fun y hy =>
    (mgf_quad_signedCov s hs y (hN1 y hy) hl').1.add (mgf_quad_signedCov s hs y (hN1 y hy) hnl').1
  have hYint : ∫ G, Y G ∂μ ≤ N.card * (2 * Real.exp (2 * n * l ^ 2)) := by
    show ∫ G, ∑ y ∈ N, (Real.exp (l * Z y G) + Real.exp ((-l) * Z y G)) ∂μ ≤ _
    rw [integral_finsetSum _ fun y hy =>
      (show Integrable (fun G => Real.exp (l * Z y G) + Real.exp ((-l) * Z y G)) μ from
        (mgf_quad_signedCov s hs y (hN1 y hy) hl').1.add
        (mgf_quad_signedCov s hs y (hN1 y hy) hnl').1)]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [integral_add (mgf_quad_signedCov s hs y (hN1 y hy) hl').1
      (mgf_quad_signedCov s hs y (hN1 y hy) hnl').1]
    have h1 := (mgf_quad_signedCov s hs y (hN1 y hy) hl').2
    have h2 := (mgf_quad_signedCov s hs y (hN1 y hy) hnl').2
    rw [neg_sq] at h2
    linarith
  obtain ⟨hLi, hLle⟩ := integral_log_one_add_le hYm hY0 hYi
  refine ⟨fun G => 3 * (Real.log (1 + Y G) / l), ?_, ?_, ?_, ?_, ?_⟩
  · exact measurable_const.mul ((Real.measurable_log.comp (measurable_const.add hYm)).div_const l)
  · intro G
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Y G by linarith [hY0 G])
    positivity
  · intro G
    refine qfBound_of_net (signedCov_isSymm s G) hN1 hN
      (div_nonneg (Real.log_nonneg (by linarith [hY0 G])) hl0.le) fun y hy => ?_
    rw [le_div_iff₀ hl0]
    have hexp : Real.exp (|Z y G| * l) ≤ 1 + Y G := by
      have hsingle : Real.exp (l * Z y G) + Real.exp ((-l) * Z y G) ≤ Y G :=
        Finset.single_le_sum (f := fun y => Real.exp (l * Z y G) + Real.exp ((-l) * Z y G))
          (fun y _ => by positivity) hy
      have : Real.exp (|Z y G| * l) ≤ Real.exp (l * Z y G) + Real.exp ((-l) * Z y G) := by
        rcases abs_cases (Z y G) with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h, mul_comm]; linarith [Real.exp_pos ((-l) * Z y G)]
        · rw [h]
          have : -Z y G * l = (-l) * Z y G := by ring
          rw [this]; linarith [Real.exp_pos (l * Z y G)]
      linarith
    exact (Real.le_log_iff_exp_le (by linarith [hY0 G])).mpr hexp
  · exact (hLi.div_const l).const_mul 3
  · rw [integral_const_mul, integral_div]
    have hlog : Real.log (1 + ∫ G, Y G ∂μ) ≤ 10 * d + 2 * n * l ^ 2 := by
      have hE : 1 ≤ (9 : ℝ) ^ d * Real.exp (2 * n * l ^ 2) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (Real.one_le_exp (by positivity))
      have hc : (N.card : ℝ) ≤ 9 ^ d := by exact_mod_cast hcard
      have h1 : 1 + ∫ G, Y G ∂μ ≤ 3 * ((9 : ℝ) ^ d * Real.exp (2 * n * l ^ 2)) := by
        have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 2 * Real.exp (2 * n * l ^ 2))
        nlinarith
      have h0 : 0 < 1 + ∫ G, Y G ∂μ := by
        have := integral_nonneg (μ := μ) (fun G => hY0 G); linarith
      refine (Real.log_le_log h0 h1).trans ?_
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_exp]
      have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h9 : Real.log 9 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)]
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have : (d : ℝ) * Real.log 9 ≤ d * 8 := mul_le_mul_of_nonneg_left h9 (by positivity)
      linarith
    have := hLle.trans hlog
    calc 3 * ((∫ G, Real.log (1 + Y G) ∂μ) / l) ≤ 3 * ((10 * d + 2 * n * l ^ 2) / l) := by
          gcongr
      _ = 3 * (10 * d + 2 * n * l ^ 2) / l := by ring

/-- **Operator-norm bound for a signed Gaussian covariance deviation**, with `C0 = 200`. -/
theorem exists_qfBound_signedCov (d n : ℕ) (s : Fin n → ℝ) (hs : ∀ i, |s i| ≤ 1) :
    ∃ r : (Fin n → Fin d → ℝ) → ℝ, Measurable r ∧ (∀ G, 0 ≤ r G) ∧
      (∀ G, QFBound (∑ i, s i • (Matrix.vecMulVec (G i) (G i) - 1)) (r G)) ∧
      Integrable r (Measure.pi fun _ : Fin n => stdGaussianPi d) ∧
      ∫ G, r G ∂(Measure.pi fun _ : Fin n => stdGaussianPi d) ≤
        200 * (Real.sqrt ((n : ℝ) * d) + d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ => 0, measurable_const, fun _ => le_rfl, fun G => ⟨?_, fun x => by simp⟩,
      integrable_const _, by simp⟩
    ext i; exact i.elim0
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hsq0 := Real.sqrt_nonneg ((n : ℝ) * d)
    by_cases hnd : (n : ℝ) ≤ 16 * d
    · obtain ⟨r, h1, h2, h3, h4, h5⟩ :=
        signedCov_bound_aux hd s hs (l := 1 / 4) (by norm_num) le_rfl
      refine ⟨r, h1, h2, h3, h4, h5.trans ?_⟩
      have : 3 * (10 * (d : ℝ) + 2 * n * (1 / 4) ^ 2) / (1 / 4) = 120 * d + 3 / 2 * n := by ring
      rw [this]; nlinarith
    · push Not at hnd
      have hn : 0 < (n : ℝ) := by linarith
      set sd := Real.sqrt d
      set sn := Real.sqrt n
      have hsd : 0 < sd := Real.sqrt_pos.mpr (by linarith)
      have hsn : 0 < sn := Real.sqrt_pos.mpr hn
      have hdd : (d : ℝ) = sd * sd := (Real.mul_self_sqrt (by positivity)).symm
      have hnn : (n : ℝ) = sn * sn := (Real.mul_self_sqrt hn.le).symm
      set l := sd / sn
      have hl0 : 0 < l := div_pos hsd hsn
      have hl : l ≤ 1 / 4 := by
        rw [div_le_iff₀ hsn]
        nlinarith
      obtain ⟨r, h1, h2, h3, h4, h5⟩ := signedCov_bound_aux hd s hs hl0 hl
      refine ⟨r, h1, h2, h3, h4, h5.trans ?_⟩
      have hsqrt : Real.sqrt ((n : ℝ) * d) = sn * sd := Real.sqrt_mul hn.le _
      have : 3 * (10 * (d : ℝ) + 2 * n * l ^ 2) / l = 36 * (sn * sd) := by
        rw [div_eq_iff hl0.ne', hdd, hnn]
        simp only [l]
        field_simp
        ring
      rw [this, hsqrt]
      nlinarith

end EllipsoidFitting.TighterWindow
