import Mathlib
import Ellipsoid.Library.linalg.psd
import Ellipsoid.Library.tighter.quadratic_form_matrix

/-! # Operator norm of a signed Gaussian covariance deviation -/

open MeasureTheory ProbabilityTheory Real Matrix

namespace EllipsoidFitting.TighterWindow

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

end EllipsoidFitting.TighterWindow
