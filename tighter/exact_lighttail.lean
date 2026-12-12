import Mathlib
import tighter.exact_sparse
import tighter.lower_hw
import tighter.quadratic_form_matrix

/-!
# KS Proposition 3.4: net and union-bound reduction (worker A11)

Unconditional infrastructure for discharging `KSLightTailHyp` (tighter/lower_exactifier.lean,
KS arXiv:2608.27372 Proposition 3.4):

* algebra of the dual nuclear-norm predicates `NucLe`/`NucGe`;
* `nucLe_adjMap_l1`: on `NormGood v` (`‖xᵢ‖² ≤ 2d` for all `i`), `‖L*λ‖_* ≤ 3√d ‖λ‖₁` (KS
  Proposition 3.4, property (ii));
* `normBad_le`: `P(¬ NormGood) ≤ m · 2 e^{-d/8}`;
* `exists_l2_net`: volumetric `δ`-net, inside the set, of any subset of the Euclidean unit ball,
  of size `≤ (1 + 2/δ)^n` (tail nets, KS (62));
* `exists_l1_grid_net`: grid `ℓ₁`-net of heads supported on `I` (KS (62));
* `card_filter_card_le`: number of supports `|I| ≤ k`;
* `lightTail_net_cover`: deterministic net reduction (KS Section 3.5, proof of Proposition 3.4,
  the step from `E_bad ∩ G_∘` to the net points);
* `lightTailBad_le`: the resulting per-`d` union bound.
-/

open MeasureTheory Filter Topology Matrix Finset
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d m : ℕ}

/-! ### Algebra of `NucLe` / `NucGe` -/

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
  push_neg at h
  obtain ⟨s', hs', h⟩ := h
  exact ⟨s', hs', fun Δ hΔ => (h Δ hΔ).le⟩

theorem adjMap_smul (v : Fin m → Fin d → ℝ) (c : ℝ) (x : Fin m → ℝ) :
    adjMap v (c • x) = c • adjMap v x := by
  simp [adjMap, Finset.smul_sum, smul_smul]

theorem adjMap_sub (v : Fin m → Fin d → ℝ) (x y : Fin m → ℝ) :
    adjMap v (x - y) = adjMap v x - adjMap v y := by
  rw [sub_eq_add_neg, adjMap_add, adjMap_neg, ← sub_eq_add_neg]

theorem l1_neg (x : Fin m → ℝ) : l1 (-x) = l1 x := by simp [l1]

theorem l1_smul {c : ℝ} (hc : 0 ≤ c) (x : Fin m → ℝ) : l1 (c • x) = c * l1 x := by
  simp [l1, abs_mul, abs_of_nonneg hc, Finset.mul_sum]

theorem sqSum_smul (c : ℝ) (x : Fin m → ℝ) : sqSum (c • x) = c ^ 2 * sqSum x := by
  simp [sqSum, mul_pow, Finset.mul_sum]

/-! ### The feature bound under `QFBound Δ 1` -/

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

theorem qfBound_neg {Δ : Mat d} {r : ℝ} (hΔ : QFBound Δ r) : QFBound (-Δ) r := by
  refine ⟨?_, fun x => ?_⟩
  · unfold Matrix.IsSymm at *; rw [transpose_neg, hΔ.1]
  · simpa [neg_mulVec, dotProduct_neg, abs_neg] using hΔ.2 x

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
    simp only [NormGood, not_forall, Set.mem_setOf_eq] at hv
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
  exact mul_le_mul_of_nonneg_left stdGaussianPoint_normBad_le zero_le'

/-! ### Volumetric `ℓ₂` nets -/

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
  haveI : Nontrivial E :=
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
    Measure.addHaar_ball μ _ (by positivity : (0 : ℝ) ≤ 1 + δ / 2), finrank_euclideanSpace_fin,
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
  push_neg at hcon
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

/-! ### Grid `ℓ₁` nets of heads -/

theorem abs_round_le_of_abs_le {x : ℝ} {N : ℕ} (h : |x| ≤ N) : |round x| ≤ (N : ℤ) := by
  have h1 := abs_sub_round x
  have h2 : |((round x : ℤ) : ℝ)| < N + 1 := by
    have : |((round x : ℤ) : ℝ)| ≤ |x| + |x - round x| := by
      have := abs_sub_abs_le_abs_sub ((round x : ℤ) : ℝ) x
      rw [abs_sub_comm] at this; linarith
    linarith
  have h3 : ((|round x| : ℤ) : ℝ) < ((N + 1 : ℤ) : ℝ) := by push_cast; exact h2
  have := Int.cast_lt.mp h3
  omega

/-- **Grid net of heads.** For `|I| ≤ k`, `R ≥ 0`, `r > 0`, the vectors supported on `I` with
`‖h‖₁ ≤ R` have an `ℓ₁`-net of radius `r` of size `≤ (2N+1)^k`, `N = ⌈R (k+1)/r⌉₊`, made of
vectors supported on `I`. -/
theorem exists_l1_grid_net {n : ℕ} (I : Finset (Fin n)) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (k : ℕ) (hk : I.card ≤ k) :
    ∃ F : Finset (Fin n → ℝ), (∀ y ∈ F, ∀ i, i ∉ I → y i = 0) ∧
      F.card ≤ (2 * ⌈R * (k + 1) / r⌉₊ + 1) ^ k ∧
      ∀ h : Fin n → ℝ, (∀ i, i ∉ I → h i = 0) → l1 h ≤ R → ∃ y ∈ F, l1 (h - y) ≤ r := by
  classical
  set N := ⌈R * (k + 1) / r⌉₊
  set ε : ℝ := r / (k + 1)
  have hε : 0 < ε := by positivity
  let T : Fin n → Finset ℤ := fun i => if i ∈ I then Finset.Icc (-(N : ℤ)) N else {0}
  let f : (Fin n → ℤ) → (Fin n → ℝ) := fun z i => ε * z i
  refine ⟨(Fintype.piFinset T).image f, ?_, ?_, ?_⟩
  · intro y hy i hi
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have := Fintype.mem_piFinset.mp hz i
    simp only [T, hi, if_false, Finset.mem_singleton] at this
    simp [f, this]
  · refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    have hT : ∀ i, (T i).card = if i ∈ I then 2 * N + 1 else 1 := by
      intro i
      by_cases hi : i ∈ I
      · simp only [T, hi, if_true, Int.card_Icc]; omega
      · simp [T, hi]
    simp only [hT]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have : (Finset.univ.filter fun i => i ∈ I) = I := by ext; simp
    rw [this]
    exact Nat.pow_le_pow_right (by omega) hk
  · intro h hh hl1
    let z : Fin n → ℤ := fun i => if i ∈ I then round (h i / ε) else 0
    refine ⟨f z, Finset.mem_image.mpr ⟨z, Fintype.mem_piFinset.mpr fun i => ?_, rfl⟩, ?_⟩
    · by_cases hi : i ∈ I
      · simp only [T, z, hi, if_true, Finset.mem_Icc]
        have hb : |h i / ε| ≤ N := by
          rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
          have h1 : |h i| ≤ R := by
            have := Finset.single_le_sum (f := fun j => |h j|) (fun j _ => abs_nonneg _)
              (Finset.mem_univ i)
            exact this.trans hl1
          have h2 : R ≤ N * ε := by
            have := Nat.le_ceil (R * (k + 1) / r)
            simp only [ε]
            rw [div_le_iff₀ hr] at this
            rw [mul_div_assoc', le_div_iff₀ (by positivity)]
            linarith
          linarith
        exact abs_le.mp (abs_round_le_of_abs_le hb)
      · simp [T, z, hi]
    · have hpt : ∀ i, |h i - f z i| ≤ if i ∈ I then ε / 2 else 0 := by
        intro i
        by_cases hi : i ∈ I
        · simp only [f, z, hi, if_true]
          have := abs_sub_round (h i / ε)
          have e : h i - ε * ((round (h i / ε) : ℤ) : ℝ) = ε * (h i / ε - round (h i / ε)) := by
            field_simp
          rw [e, abs_mul, abs_of_pos hε]
          nlinarith
        · simp [f, z, hi, hh i hi]
      calc l1 (h - f z) = ∑ i, |h i - f z i| := rfl
        _ ≤ ∑ i, (if i ∈ I then ε / 2 else 0) := Finset.sum_le_sum fun i _ => hpt i
        _ = I.card * (ε / 2) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ ≤ r := by
            have hk' : (I.card : ℝ) ≤ k := by exact_mod_cast hk
            have hq : 0 < ε := hε
            have e : ((k : ℝ) + 1) * ε = r := by simp only [ε]; field_simp
            have hc0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
            nlinarith

/-! ### Counting supports -/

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

/-! ### Deterministic net reduction -/

/-- The unit `K`-light tails supported off `I`. -/
def lightSphere (K : ℝ) (d : ℕ) (I : Finset (Fin m)) : Set (Fin m → ℝ) :=
  {t | (∀ i, i ∈ I → t i = 0) ∧ IsLight K d t ∧ sqSum t = 1}

theorem nucGe_of_l2_eq_zero {A : Mat d} {γ : ℝ} {t : Fin m → ℝ} (ht : l2 t = 0) :
    NucGe A (γ * d * l2 t) := by
  rw [ht, mul_zero]; exact nucGe_zero A

/-- **Deterministic net reduction (KS Section 3.5).** On `UpperGood Cu` and `NormGood`, a
violation of `LightTailGood K γ C0` produces a support `I` and net points `h₀ ∈ Hnet I`,
`t₀ ∈ Tnet I` with `‖L*(h₀ + t₀)‖_* ≤ 2γd`. -/
theorem lightTail_net_cover (hd : 0 < d) {K γ C0 Cu : ℝ} (hγ : 0 < γ) (hCu : 0 < Cu)
    (Tnet Hnet : Finset (Fin m) → Finset (Fin m → ℝ))
    (hT : ∀ I, ∀ t ∈ lightSphere K d I, ∃ t₀ ∈ Tnet I, l2 (t - t₀) ≤ γ / (2 * Cu))
    (hH : ∀ I : Finset (Fin m), (I.card : ℝ) ≤ C0 * d * Real.log d →
      ∀ h : Fin m → ℝ, (∀ i, i ∉ I → h i = 0) → l1 h ≤ (d : ℝ) ^ (2 / 3 : ℝ) →
      ∃ h₀ ∈ Hnet I, l1 (h - h₀) ≤ γ * Real.sqrt d / 6)
    {v : Fin m → Fin d → ℝ} (hU : UpperGood Cu v) (hN : NormGood v)
    (hL : ¬ LightTailGood K γ C0 v) :
    ∃ I : Finset (Fin m), (I.card : ℝ) ≤ C0 * d * Real.log d ∧
      ∃ h₀ ∈ Hnet I, ∃ t₀ ∈ Tnet I, NucLe (adjMap v (h₀ + t₀)) (2 * γ * d) := by
  unfold LightTailGood at hL
  push_neg at hL
  obtain ⟨I, hI, h, t, hh, ht, hlight, hl1, hng⟩ := hL
  refine ⟨I, hI, ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hl2pos : 0 < l2 t := by
    rcases (l2_nonneg t).eq_or_lt with h0 | h0
    · exact absurd (nucGe_of_l2_eq_zero h0.symm) hng
    · exact h0
  obtain ⟨s', hs', hle⟩ := exists_nucLe_of_not_nucGe hng
  set c := (l2 t)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.mpr hl2pos
  have hsq : sqSum t = l2 t ^ 2 := (Real.sq_sqrt (sqSum_nonneg t)).symm
  -- normalized tail and head
  have ht' : c • t ∈ lightSphere K d I := by
    refine ⟨fun i hi => by simp [ht i hi], fun i => ?_, ?_⟩
    · rw [sqSum_smul, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hlight i) (sq_nonneg c)
    · rw [sqSum_smul, hsq, hc, ← mul_pow, inv_mul_cancel₀ hl2pos.ne', one_pow]
  have hh' : ∀ i, i ∉ I → (c • h) i = 0 := fun i hi => by simp [hh i hi]
  have hl1' : l1 (c • h) ≤ (d : ℝ) ^ (2 / 3 : ℝ) := by
    rw [l1_smul hc0.le]
    calc c * l1 h ≤ c * ((d : ℝ) ^ (2 / 3 : ℝ) * l2 t) := mul_le_mul_of_nonneg_left hl1 hc0.le
      _ = _ := by rw [hc]; field_simp
  obtain ⟨t₀, ht₀, hdt⟩ := hT I _ ht'
  obtain ⟨h₀, hh₀, hdh⟩ := hH I hI _ hh' hl1'
  refine ⟨h₀, hh₀, t₀, ht₀, ?_⟩
  -- the three pieces
  have e : adjMap v (h₀ + t₀) =
      c • adjMap v (h + t) + adjMap v (h₀ - c • h) + adjMap v (t₀ - c • t) := by
    rw [← adjMap_smul, ← adjMap_add, ← adjMap_add]
    congr 1; funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have p1 : NucLe (c • adjMap v (h + t)) (c * s') := nucLe_smul hc0.le hle
  have p2 : NucLe (adjMap v (h₀ - c • h)) (3 * Real.sqrt d * (γ * Real.sqrt d / 6)) := by
    refine nucLe_mono (nucLe_adjMap_l1 hd hN _) ?_
    rw [← l1_neg, neg_sub]
    exact mul_le_mul_of_nonneg_left hdh (by positivity)
  have p3 : NucLe (adjMap v (t₀ - c • t)) (Cu * d * (γ / (2 * Cu))) := by
    refine nucLe_mono (hU _) ?_
    rw [← l2_neg, neg_sub]
    exact mul_le_mul_of_nonneg_left hdt (by positivity)
  rw [e]
  refine nucLe_mono (nucLe_add (nucLe_add p1 p2) p3) ?_
  have hsd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
  have hcs : c * s' < γ * d := by
    calc c * s' < c * (γ * d * l2 t) := mul_lt_mul_of_pos_left hs' hc0
      _ = γ * d := by rw [hc]; field_simp
  have e2 : 3 * Real.sqrt d * (γ * Real.sqrt d / 6) = γ * d / 2 := by
    rw [show 3 * Real.sqrt d * (γ * Real.sqrt d / 6) = γ * (Real.sqrt d * Real.sqrt d) / 2 by ring,
      hsd]
  have e3 : Cu * d * (γ / (2 * Cu)) = γ * d / 2 := by field_simp
  rw [e2, e3]
  linarith

/-! ### Per-`d` union bound -/

/-- Grid-net size parameter for the heads. -/
noncomputable def headN (γ C0 : ℝ) (d : ℕ) : ℕ :=
  ⌈(d : ℝ) ^ (2 / 3 : ℝ) * (⌊C0 * d * Real.log d⌋₊ + 1) / (γ * Real.sqrt d / 6)⌉₊

/-- **Per-`d` union bound for KS Proposition 3.4.** For any event `G` and any bound `p` on
`P(G ∩ {‖L*(h+t)‖_* ≤ 2γd})` over admissible fixed pairs, the light-tail failure probability is
at most `P(¬ UpperGood) + P(¬ NormGood) + P(Gᶜ) + |supports| · |head net| · |tail net| · p`. -/
theorem lightTailBad_le (hd : 0 < d) {K γ C0 Cu : ℝ} (hγ : 0 < γ) (hCu : 0 < Cu)
    (G : Set (Fin m → Fin d → ℝ)) (p : ℝ≥0∞)
    (hp : ∀ I : Finset (Fin m), (I.card : ℝ) ≤ C0 * d * Real.log d →
      ∀ h t : Fin m → ℝ, (∀ i, i ∉ I → h i = 0) → (∀ i, i ∈ I → t i = 0) →
        IsLight K d t → sqSum t = 1 →
        stdGaussianSample d m (G ∩ {v | NucLe (adjMap v (h + t)) (2 * γ * d)}) ≤ p) :
    stdGaussianSample d m {v | ¬ LightTailGood K γ C0 v} ≤
      stdGaussianSample d m {v | ¬ UpperGood Cu v} + stdGaussianSample d m {v | ¬ NormGood v} +
        stdGaussianSample d m Gᶜ +
        (((⌊C0 * d * Real.log d⌋₊ + 1) * (m + 1) ^ ⌊C0 * d * Real.log d⌋₊ *
          (2 * headN γ C0 d + 1) ^ ⌊C0 * d * Real.log d⌋₊ *
          ⌊(1 + 2 / (γ / (2 * Cu))) ^ m⌋₊ : ℕ) : ℝ≥0∞) * p := by
  classical
  set k := ⌊C0 * d * Real.log d⌋₊
  set δ := γ / (2 * Cu)
  have hδ : 0 < δ := by positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : 0 < γ * Real.sqrt d / 6 := by have := Real.sqrt_pos.mpr hd0; positivity
  -- nets
  have hTex : ∀ I : Finset (Fin m), ∃ F : Finset (Fin m → ℝ), (↑F ⊆ lightSphere K d I) ∧
      (F.card : ℝ) ≤ (1 + 2 / δ) ^ m ∧ ∀ x ∈ lightSphere K d I, ∃ y ∈ F, l2 (x - y) ≤ δ :=
    fun I => exists_l2_net _ (fun x (hx : x ∈ lightSphere K d I) => hx.2.2.le) hδ
  choose Tnet hT1 hT2 hT3 using hTex
  have hHex : ∀ I : Finset (Fin m), ∃ F : Finset (Fin m → ℝ),
      (∀ y ∈ F, ∀ i, i ∉ I → y i = 0) ∧ F.card ≤ (2 * headN γ C0 d + 1) ^ k ∧
      ((I.card : ℝ) ≤ C0 * d * Real.log d →
        ∀ h : Fin m → ℝ, (∀ i, i ∉ I → h i = 0) → l1 h ≤ (d : ℝ) ^ (2 / 3 : ℝ) →
          ∃ y ∈ F, l1 (h - y) ≤ γ * Real.sqrt d / 6) := by
    intro I
    by_cases hI : I.card ≤ k
    · obtain ⟨F, h1, h2, h3⟩ := exists_l1_grid_net I (R := (d : ℝ) ^ (2 / 3 : ℝ))
        (by positivity) hr k hI
      exact ⟨F, h1, h2, fun _ => h3⟩
    · refine ⟨∅, by simp, by simp, fun hc => absurd (Nat.le_floor hc) hI⟩
  choose Hnet hH1 hH2 hH3 using hHex
  set S := Finset.univ.filter fun I : Finset (Fin m) => (I.card : ℝ) ≤ C0 * d * Real.log d
  -- covering of the bad event
  have hsub : {v : Fin m → Fin d → ℝ | ¬ LightTailGood K γ C0 v} ⊆
      (({v | ¬ UpperGood Cu v} ∪ {v | ¬ NormGood v}) ∪ Gᶜ) ∪
        ⋃ I ∈ S, ⋃ h₀ ∈ Hnet I, ⋃ t₀ ∈ Tnet I,
          (G ∩ {v | NucLe (adjMap v (h₀ + t₀)) (2 * γ * d)}) := by
    intro v hv
    by_cases hU : UpperGood Cu v
    · by_cases hN : NormGood v
      · by_cases hG : v ∈ G
        · right
          obtain ⟨I, hI, h₀, hh₀, t₀, ht₀, hle⟩ :=
            lightTail_net_cover hd hγ hCu Tnet Hnet hT3 hH3 hU hN hv
          simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
          exact ⟨I, by simp [S, hI], h₀, hh₀, t₀, ht₀, hG, hle⟩
        · left; right; exact hG
      · left; left; right; exact hN
    · left; left; left; exact hU
  -- the sum
  have hsum : stdGaussianSample d m (⋃ I ∈ S, ⋃ h₀ ∈ Hnet I, ⋃ t₀ ∈ Tnet I,
      (G ∩ {v | NucLe (adjMap v (h₀ + t₀)) (2 * γ * d)})) ≤
      ((S.card * ((2 * headN γ C0 d + 1) ^ k * ⌊(1 + 2 / δ) ^ m⌋₊) : ℕ) : ℝ≥0∞) * p := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hI : ∀ I ∈ S, stdGaussianSample d m (⋃ h₀ ∈ Hnet I, ⋃ t₀ ∈ Tnet I,
        (G ∩ {v | NucLe (adjMap v (h₀ + t₀)) (2 * γ * d)})) ≤
        (((2 * headN γ C0 d + 1) ^ k * ⌊(1 + 2 / δ) ^ m⌋₊ : ℕ) : ℝ≥0∞) * p := by
      intro I hIS
      have hIc : (I.card : ℝ) ≤ C0 * d * Real.log d := by simpa [S] using hIS
      refine (measure_biUnion_finset_le _ _).trans ?_
      have h1 : ∀ h₀ ∈ Hnet I, stdGaussianSample d m (⋃ t₀ ∈ Tnet I,
          (G ∩ {v | NucLe (adjMap v (h₀ + t₀)) (2 * γ * d)})) ≤ ((Tnet I).card : ℝ≥0∞) * p := by
        intro h₀ hh₀
        refine (measure_biUnion_finset_le _ _).trans ?_
        have h2 : ∀ t₀ ∈ Tnet I, stdGaussianSample d m
            (G ∩ {v | NucLe (adjMap v (h₀ + t₀)) (2 * γ * d)}) ≤ p := by
          intro t₀ ht₀
          have ht := hT1 I ht₀
          exact hp I hIc h₀ t₀ (hH1 I h₀ hh₀) ht.1 ht.2.1 ht.2.2
        refine (Finset.sum_le_sum h2).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ zero_le'
      have hTc : (Tnet I).card ≤ ⌊(1 + 2 / δ) ^ m⌋₊ := Nat.le_floor (hT2 I)
      have hHc := hH2 I
      rw [← Nat.cast_mul]
      exact_mod_cast Nat.mul_le_mul hHc hTc
    refine (Finset.sum_le_sum hI).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ zero_le'
    push_cast; exact le_rfl
  have hScard : S.card ≤ (k + 1) * (m + 1) ^ k := by
    refine le_trans (Finset.card_le_card ?_) (card_filter_card_le m k)
    intro I hI
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
    exact Nat.le_floor hI
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    (hsum.trans (mul_le_mul_of_nonneg_right ?_ zero_le'))))
  have : S.card * ((2 * headN γ C0 d + 1) ^ k * ⌊(1 + 2 / δ) ^ m⌋₊) ≤
      (k + 1) * (m + 1) ^ k * (2 * headN γ C0 d + 1) ^ k * ⌊(1 + 2 / δ) ^ m⌋₊ := by
    rw [mul_assoc ((k + 1) * (m + 1) ^ k), mul_assoc (k + 1)]
    rw [← mul_assoc (k + 1)]
    exact Nat.mul_le_mul_right _ hScard
  exact_mod_cast this

end EllipsoidFitting.TighterWindow
