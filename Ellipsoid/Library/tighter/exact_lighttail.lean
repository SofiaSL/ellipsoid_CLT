import Mathlib
import Ellipsoid.Library.linalg.psd
import Ellipsoid.Library.tighter.exact_sparse
import Ellipsoid.Library.tighter.lower_hw

/-! # Euclidean nets, support counts and the common row norm event -/

open MeasureTheory Filter Topology Matrix Finset
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d m : ℕ}

theorem nucLe_mono {M : Mat d} {s r : ℝ} (h : NucLe M s) (hsr : s ≤ r) : NucLe M r :=
  fun Δ hΔ => (h Δ hΔ).trans hsr

theorem nucLe_add {A B : Mat d} {s r : ℝ} (hA : NucLe A s) (hB : NucLe B r) :
    NucLe (A + B) (s + r) := by
  intro Δ hΔ; rw [frobInner_add_left]; exact add_le_add (hA Δ hΔ) (hB Δ hΔ)

theorem nucLe_smul {A : Mat d} {s c : ℝ} (hc : 0 ≤ c) (hA : NucLe A s) :
    NucLe (c • A) (c * s) := by
  intro Δ hΔ; rw [frobInner_smul_left]; exact mul_le_mul_of_nonneg_left (hA Δ hΔ) hc

theorem qfBound_zero_one : QFBound (0 : Mat d) 1 :=
  ⟨by simp [Matrix.IsSymm], fun x => by simp [dot_self_nonneg x]⟩

theorem nucGe_zero (A : Mat d) : NucGe A 0 := by
  intro s' hs'
  refine ⟨0, qfBound_zero_one, ?_⟩
  simp [frobInner_eq_sum]; linarith

theorem exists_nucLe_of_not_nucGe {A : Mat d} {s : ℝ} (h : ¬ NucGe A s) :
    ∃ s' < s, NucLe A s' := by
  unfold NucGe at h
  push Not at h
  obtain ⟨s', hs', h⟩ := h
  exact ⟨s', hs', fun Δ hΔ => (h Δ hΔ).le⟩

theorem adjMap_smul (v : Fin m → Fin d → ℝ) (c : ℝ) (x : Fin m → ℝ) :
    adjMap v (c • x) = c • adjMap v x := by
  simp [adjMap, Finset.smul_sum, smul_smul]

theorem l1_neg (x : Fin m → ℝ) : l1 (-x) = l1 x := by simp [l1]

theorem l1_smul {c : ℝ} (hc : 0 ≤ c) (x : Fin m → ℝ) : l1 (c • x) = c * l1 x := by
  simp [l1, abs_mul, abs_of_nonneg hc, Finset.mul_sum]

theorem sqSum_smul (c : ℝ) (x : Fin m → ℝ) : sqSum (c • x) = c ^ 2 * sqSum x := by
  simp [sqSum, mul_pow, Finset.mul_sum]

theorem diag_le_of_qfBound {Δ : Mat d} (hΔ : QFBound Δ 1) (i : Fin d) : |Δ i i| ≤ 1 := by
  have h := hΔ.2 (Pi.single i 1)
  simpa [mulVec_single, dotProduct_single, single_dotProduct] using h

theorem abs_trace_le_of_qfBound {Δ : Mat d} (hΔ : QFBound Δ 1) : |Δ.trace| ≤ d := by
  unfold Matrix.trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |Matrix.diag Δ i| ≤ ∑ _i : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => diag_le_of_qfBound hΔ i
    _ = d := by simp

theorem abs_frobInner_feature_le_op (g : Fin d → ℝ) {Δ : Mat d} (hΔ : QFBound Δ 1) :
    |frobInner (feature d g) Δ| ≤ (g ⬝ᵥ g + d) / Real.sqrt d := by
  rw [frobInner_feature, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have h1 : |g ⬝ᵥ (Δ *ᵥ g)| ≤ g ⬝ᵥ g := by simpa using hΔ.2 g
  have h2 := abs_trace_le_of_qfBound hΔ
  calc |g ⬝ᵥ (Δ *ᵥ g) - Δ.trace| ≤ |g ⬝ᵥ (Δ *ᵥ g)| + |Δ.trace| := abs_sub _ _
    _ ≤ _ := by linarith

/-- KS Proposition 3.4 (ii) event: `‖xᵢ‖² ≤ 2d` for every sample. -/
def NormGood (v : Fin m → Fin d → ℝ) : Prop := ∀ i, v i ⬝ᵥ v i ≤ 2 * d

/-- **KS Proposition 3.4 (ii).** On `NormGood`, `‖L*_X λ‖_* ≤ 3 √d ‖λ‖₁`. -/
theorem nucLe_adjMap_l1 (hd : 0 < d) {v : Fin m → Fin d → ℝ} (hv : NormGood v)
    (x : Fin m → ℝ) : NucLe (adjMap v x) (3 * Real.sqrt d * l1 x) := by
  intro Δ hΔ
  rw [frobInner_adjMap_left, mul_comm _ (l1 x)]
  apply sum_mul_le_l1_mul
  intro i
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  refine (abs_frobInner_feature_le_op (v i) hΔ).trans ?_
  rw [div_le_iff₀ hs]
  have := hv i
  have e : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
  nlinarith

theorem measurableSet_normBad_point :
    MeasurableSet {x : Fin d → ℝ | ¬ x ⬝ᵥ x ≤ 2 * d} := by
  have : Measurable fun x : Fin d → ℝ => x ⬝ᵥ x := by simp only [dotProduct]; fun_prop
  simpa only [not_le] using measurableSet_lt measurable_const this

theorem qfBound_one_one : QFBound (1 : Mat d) 1 :=
  ⟨by simp [Matrix.IsSymm], fun x => by simp [abs_of_nonneg (dot_self_nonneg x)]⟩

theorem stdGaussianPoint_normBad_le :
    stdGaussianPoint d {x : Fin d → ℝ | ¬ x ⬝ᵥ x ≤ 2 * d} ≤
      ENNReal.ofReal (2 * Real.exp (-(d / 8 : ℝ))) :=
  (measure_mono norm_sq_event_subset).trans
    (stdGaussianPoint_quadForm_two_sided (1 : Mat d) qfBound_one_one zero_le_one
      (by positivity))

/-- `P(¬ NormGood) ≤ m · 2 e^{-d/8}`. -/
theorem normBad_le :
    stdGaussianSample d m {v | ¬ NormGood v} ≤ m * ENNReal.ofReal (2 * Real.exp (-(d / 8 : ℝ))) := by
  have hsub : {v : Fin m → Fin d → ℝ | ¬ NormGood v} ⊆
      ⋃ i, (fun v : Fin m → Fin d → ℝ => v i) ⁻¹' {x | ¬ x ⬝ᵥ x ≤ 2 * d} := by
    intro v hv
    simp only [NormGood, not_forall, Set.mem_ofPred_eq] at hv
    obtain ⟨i, hi⟩ := hv
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have hp : ∀ i : Fin m, stdGaussianSample d m
      ((fun v : Fin m → Fin d → ℝ => v i) ⁻¹' {x | ¬ x ⬝ᵥ x ≤ 2 * d}) =
      stdGaussianPoint d {x | ¬ x ⬝ᵥ x ≤ 2 * d} := by
    intro i
    exact (measurePreserving_eval (μ := fun _ : Fin m => stdGaussianPoint d) i).measure_preimage
      measurableSet_normBad_point.nullMeasurableSet
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left stdGaussianPoint_normBad_le zero_le

theorem dist_toLp_eq_l2 {n : ℕ} (x y : Fin n → ℝ) :
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 y) = l2 (x - y) := by
  rw [EuclideanSpace.dist_eq]
  simp [l2, sqSum, Real.dist_eq, sq_abs]

theorem norm_toLp_eq_l2 {n : ℕ} (x : Fin n → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ = l2 x := by
  rw [EuclideanSpace.norm_eq]
  simp [l2, sqSum, Real.norm_eq_abs, sq_abs]

/-- A finite `δ`-separated subset of `S`. -/
def IsSepIn {n : ℕ} (S : Set (Fin n → ℝ)) (δ : ℝ) (F : Finset (Fin n → ℝ)) : Prop :=
  (↑F ⊆ S) ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ < l2 (x - y)

theorem card_le_of_isSepIn {n : ℕ} {S : Set (Fin n → ℝ)} (hS : ∀ x ∈ S, sqSum x ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) {F : Finset (Fin n → ℝ)} (hF : IsSepIn S δ F) :
    (F.card : ℝ) ≤ (1 + 2 / δ) ^ n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : F.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
    simp only [pow_zero]; exact_mod_cast this
  set E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  set μ := (volume : Measure E)
  let e : (Fin n → ℝ) → E := fun x => WithLp.toLp 2 x
  have hdisj : (F : Set (Fin n → ℝ)).PairwiseDisjoint (fun x => Metric.ball (e x) (δ / 2)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have h1 := hF.2 x hx y hy hxy
    rw [← dist_toLp_eq_l2] at h1
    rw [Metric.mem_ball] at hzx hzy
    have := dist_triangle (e x) z (e y)
    rw [dist_comm (e x) z] at this
    change δ < dist (e x) (e y) at h1
    linarith
  have hsub : (⋃ x ∈ F, Metric.ball (e x) (δ / 2)) ⊆ Metric.ball (0 : E) (1 + δ / 2) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨x, hx, hz⟩ := hz
    rw [Metric.mem_ball] at hz ⊢
    have h1 : ‖e x‖ ≤ 1 := by
      change ‖(WithLp.toLp 2 x : E)‖ ≤ 1
      rw [norm_toLp_eq_l2, l2, Real.sqrt_le_one]
      exact hS x (hF.1 hx)
    have := dist_triangle z (e x) 0
    rw [dist_zero_right (e x)] at this
    linarith
  have h1 := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at h1
  simp only [Measure.addHaar_ball μ _ (by positivity : (0 : ℝ) ≤ δ / 2),
    Measure.addHaar_ball μ _ (by positivity : (0 : ℝ) ≤ 1 + δ / 2),
    Finset.sum_const, nsmul_eq_mul] at h1
  have hB0 : μ (Metric.ball 0 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
  have hBt : μ (Metric.ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← mul_assoc] at h1
  have h2 := (ENNReal.mul_le_mul_iff_left hB0 hBt).mp h1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have hfr : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  rw [hfr] at h2
  have e2 : (1 + δ / 2) ^ n = (1 + 2 / δ) ^ n * (δ / 2) ^ n := by
    rw [← mul_pow]; congr 1; field_simp; ring
  rw [e2] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- **Volumetric net.** Every subset `S` of the Euclidean unit ball has a `δ`-net `F ⊆ S` with
`|F| ≤ (1 + 2/δ)^n`. -/
theorem exists_l2_net {n : ℕ} (S : Set (Fin n → ℝ)) (hS : ∀ x ∈ S, sqSum x ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ F : Finset (Fin n → ℝ), (↑F ⊆ S) ∧ (F.card : ℝ) ≤ (1 + 2 / δ) ^ n ∧
      ∀ x ∈ S, ∃ y ∈ F, l2 (x - y) ≤ δ := by
  classical
  set B := ⌊(1 + 2 / δ) ^ n⌋₊
  let P : ℕ → Prop := fun k => ∃ F : Finset (Fin n → ℝ), IsSepIn S δ F ∧ F.card = k
  have hP0 : P 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  have hcardB : ∀ F, IsSepIn S δ F → F.card ≤ B := fun F hF =>
    Nat.le_floor (card_le_of_isSepIn hS hδ hF)
  obtain ⟨F, hF, hFk⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le B) hP0
  refine ⟨F, hF.1, card_le_of_isSepIn hS hδ hF, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hxF : x ∉ F := fun h => by have := hcon x h; simp [l2, sqSum] at this; linarith
  have hF' : IsSepIn S δ (insert x F) := by
    refine ⟨?_, fun a ha b hb hab => ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · exact hF.1 hz
    · rcases Finset.mem_insert.mp ha with hax | haF <;>
        rcases Finset.mem_insert.mp hb with hbx | hbF
      · exact absurd (hax.trans hbx.symm) hab
      · rw [hax]; exact hcon b hbF
      · rw [hbx, ← l2_neg, neg_sub]; exact hcon a haF
      · exact hF.2 a haF b hbF hab
  have := Nat.le_findGreatest (P := P) (hcardB _ hF') ⟨_, hF', rfl⟩
  rw [Finset.card_insert_of_notMem hxF, ← hFk] at this
  omega

theorem card_filter_card_le (n k : ℕ) :
    (Finset.univ.filter fun I : Finset (Fin n) => I.card ≤ k).card ≤ (k + 1) * (n + 1) ^ k := by
  classical
  have hsub : (Finset.univ.filter fun I : Finset (Fin n) => I.card ≤ k) ⊆
      (Finset.range (k + 1)).biUnion fun j => Finset.powersetCard j Finset.univ := by
    intro I hI
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨I.card, by omega, Finset.subset_univ _, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ j ∈ Finset.range (k + 1), (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card
      ≤ ∑ _j ∈ Finset.range (k + 1), (n + 1) ^ k := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        have hj' : j ≤ k := by simp at hj; omega
        exact (Nat.choose_le_pow n j).trans ((Nat.pow_le_pow_left (by omega) j).trans
          (Nat.pow_le_pow_right (by omega) hj'))
    _ = (k + 1) * (n + 1) ^ k := by simp

/-- The unit `K`-light tails supported off `I`. -/
def lightSphere (K : ℝ) (d : ℕ) (I : Finset (Fin m)) : Set (Fin m → ℝ) :=
  {t | (∀ i, i ∈ I → t i = 0) ∧ IsLight K d t ∧ sqSum t = 1}

theorem nucGe_of_l2_eq_zero {A : Mat d} {γ : ℝ} {t : Fin m → ℝ} (ht : l2 t = 0) :
    NucGe A (γ * d * l2 t) := by
  rw [ht, mul_zero]; exact nucGe_zero A

end EllipsoidFitting.TighterWindow
