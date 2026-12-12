import Mathlib
import tighter.lower_conditional
import tighter.quadratic_form_matrix

/-!
# Discharging the leave-one-out Hanson–Wright hypothesis (worker A03)

Proves `LOOHansonWrightHyp (mMinus (fK K)) betaL (lowerEpsK K) (lowerBoxK K)` for every `K > 0`
from A05's Gaussian quadratic-form tail `stdGaussianPoint_quadForm_two_sided`
(`tighter/quadratic_form_matrix.lean`). No new hypothesis.

Route (prose Section 4 (L3) and Section 9):
1. A countable dense set `t` of the domain `D × ℝ` (separability). Every `ε`-approximate
   leave-one-out minimizer `(R, c)` has a point `q ∈ t` with objective `≤ (value) + 2ε` relative
   to `t`, `‖q‖_F² ≤ ρ + 1` and `|⟨W_k, q⟩ - ⟨W_k, R⟩| < 1` (continuity).
2. The resulting event is a countable union of measurable sets, so Fubini applies after the
   measure-preserving split `x_k × (x_j)_{j≠k}` (`measurePreserving_piFinSuccAbove`).
3. For fixed `(x_j)_{j≠k}` all such `q` lie within `δ² = 4 ε d / β` of each other (midpoint strong
   convexity of the ridge objective on the convex box), so the section is contained in a single
   quadratic-form tail event plus `{‖x_k‖² > 2d}`, each bounded by A05's tail.
4. Union over `k ≤ m` and the scalar rates.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal BigOperators

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d n : ℕ}

/-! ### Deterministic linear algebra -/

theorem lowerBox_mid {a b : ℝ} {R₁ R₂ : Mat d} (h₁ : R₁ ∈ lowerBox d a b) (h₂ : R₂ ∈ lowerBox d a b) :
    (1 / 2 : ℝ) • (R₁ + R₂) ∈ lowerBox d a b := by
  obtain ⟨⟨s₁, l₁⟩, ⟨u₁, v₁⟩, t₁⟩ := h₁
  obtain ⟨⟨s₂, l₂⟩, ⟨u₂, v₂⟩, t₂⟩ := h₂
  have hq : ∀ x : Fin d → ℝ, x ⬝ᵥ (((1 / 2 : ℝ) • (R₁ + R₂)) *ᵥ x) =
      (1 / 2) * (x ⬝ᵥ (R₁ *ᵥ x) + x ⬝ᵥ (R₂ *ᵥ x)) := by
    intro x; simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]; ring
  refine ⟨⟨(s₁.add s₂).smul _, fun x => ?_⟩, ⟨?_, fun x => ?_⟩, ?_⟩
  · rw [hq]; nlinarith [l₁ x, l₂ x]
  · have : b • (1 : Mat d) - (1 / 2 : ℝ) • (R₁ + R₂) =
        (1 / 2 : ℝ) • ((b • (1 : Mat d) - R₁) + (b • (1 : Mat d) - R₂)) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    rw [this]; exact (u₁.add u₂).smul _
  · have h1 := v₁ x
    have h2 := v₂ x
    simp only [sub_mulVec, dotProduct_sub, smul_mulVec, add_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, one_mulVec] at h1 h2 ⊢
    nlinarith
  · rw [trace_smul, trace_add, t₁, t₂]; simp; ring

theorem qfBound_of_lowerBox {a b : ℝ} (ha : 0 ≤ a) {R : Mat d} (h : R ∈ lowerBox d a b) :
    QFBound R b := by
  obtain ⟨⟨s, l⟩, ⟨_, u⟩, _⟩ := h
  refine ⟨s, fun x => ?_⟩
  have h1 := l x
  have h2 := u x
  simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
    one_mulVec] at h2
  have hx := dot_self_nonneg x
  rw [abs_le]
  constructor <;> nlinarith

/-- Cauchy–Schwarz for the Frobenius pairing. -/
theorem abs_frobInner_le (A B : Mat d) :
    |frobInner A B| ≤ Real.sqrt (frobInner A A) * Real.sqrt (frobInner B B) := by
  rw [← Real.sqrt_mul (frobInner_self_nonneg A)]
  apply Real.abs_le_sqrt
  simp only [frobInner_eq_sum]
  have e : ∀ C D : Mat d, ∑ i, ∑ j, C i j * D i j =
      ∑ p ∈ (Finset.univ : Finset (Fin d)) ×ˢ Finset.univ, C p.1 p.2 * D p.1 p.2 := by
    intro C D; rw [Finset.sum_product]
  rw [e A B, e A A, e B B]
  have := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.univ : Finset (Fin d)) ×ˢ Finset.univ)
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  simpa [sq] using this

theorem frobInner_vecMulVec_vecMulVec (g : Fin d → ℝ) :
    frobInner (vecMulVec g g) (vecMulVec g g) = (g ⬝ᵥ g) ^ 2 := by
  rw [frobInner_vecMulVec_self, vecMulVec_mulVec]
  simp [dotProduct_smul, sq]

/-- `|⟨W(g), Δ⟩| ≤ (‖g‖² + √d) ‖Δ‖_F / √d`. -/
theorem abs_frobInner_feature_le (hd : 0 < d) (g : Fin d → ℝ) (Δ : Mat d) :
    |frobInner (feature d g) Δ| ≤ ((g ⬝ᵥ g) + Real.sqrt d) * Real.sqrt (frobInner Δ Δ) /
      Real.sqrt d := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  rw [frobInner_feature, abs_mul, abs_inv, abs_of_pos hsd, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hsd.le
  have h1 : |g ⬝ᵥ (Δ *ᵥ g)| ≤ (g ⬝ᵥ g) * Real.sqrt (frobInner Δ Δ) := by
    rw [← frobInner_vecMulVec_self]
    refine (abs_frobInner_le _ _).trans (le_of_eq ?_)
    rw [frobInner_vecMulVec_vecMulVec, Real.sqrt_sq (dot_self_nonneg g)]
  have h2 : |Δ.trace| ≤ Real.sqrt d * Real.sqrt (frobInner Δ Δ) := by
    rw [← frobInner_one_left]
    refine (abs_frobInner_le _ _).trans (le_of_eq ?_)
    rw [frobInner_one_one]
  calc |g ⬝ᵥ (Δ *ᵥ g) - Δ.trace| ≤ |g ⬝ᵥ (Δ *ᵥ g)| + |Δ.trace| := abs_sub _ _
    _ ≤ _ := by nlinarith

/-! ### Strong convexity of the leave-one-out objective -/

theorem frobInner_mid (Z R₁ R₂ : Mat d) :
    frobInner Z ((1 / 2 : ℝ) • (R₁ + R₂)) = (frobInner Z R₁ + frobInner Z R₂) / 2 := by
  rw [frobInner_smul_right', frobInner_add_right]; ring

theorem frobInner_mid_mid (R₁ R₂ : Mat d) :
    frobInner ((1 / 2 : ℝ) • (R₁ + R₂)) ((1 / 2 : ℝ) • (R₁ + R₂)) =
      (frobInner R₁ R₁ + 2 * frobInner R₁ R₂ + frobInner R₂ R₂) / 4 := by
  rw [frobInner_smul_left, frobInner_mid, frobInner_add_left, frobInner_add_left,
    frobInner_comm R₂ R₁]; ring

theorem frobInner_sub_sub (R₁ R₂ : Mat d) :
    frobInner (R₁ - R₂) (R₁ - R₂) = frobInner R₁ R₁ - 2 * frobInner R₁ R₂ + frobInner R₂ R₂ := by
  rw [frobInner_sub_left', frobInner_sub_right, frobInner_sub_right, frobInner_comm R₂ R₁]; ring

/-- Midpoint identity: the defect is at least `β ((2/d)‖ΔR‖² + Δc²)/2`. -/
theorem phiObjLOO_mid (Z : Fin n → Mat d) {β : ℝ} (k : Fin n) (R₁ R₂ : Mat d) (c₁ c₂ : ℝ) :
    β * ((2 / d) * frobInner (R₁ - R₂) (R₁ - R₂) + (c₁ - c₂) ^ 2) / 2 ≤
      phiObjLOO Z β k R₁ c₁ + phiObjLOO Z β k R₂ c₂ -
        2 * phiObjLOO Z β k ((1 / 2 : ℝ) • (R₁ + R₂)) ((c₁ + c₂) / 2) := by
  unfold phiObjLOO
  rw [frobInner_mid_mid, frobInner_sub_sub]
  simp only [frobInner_mid]
  set S := Finset.univ.erase k
  have hsum : ∑ i ∈ S, (c₁ - frobInner (Z i) R₁) ^ 2 + ∑ i ∈ S, (c₂ - frobInner (Z i) R₂) ^ 2 -
      2 * ∑ i ∈ S, ((c₁ + c₂) / 2 - (frobInner (Z i) R₁ + frobInner (Z i) R₂) / 2) ^ 2 =
      ∑ i ∈ S, ((c₁ - c₂) - (frobInner (Z i) R₁ - frobInner (Z i) R₂)) ^ 2 / 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpos : 0 ≤ ∑ i ∈ S, ((c₁ - c₂) - (frobInner (Z i) R₁ - frobInner (Z i) R₂)) ^ 2 / 2 :=
    Finset.sum_nonneg fun i _ => by positivity
  have hn : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
  nlinarith [mul_nonneg hn hpos]

/-! ### Continuity, measurability, a countable dense set -/

theorem continuous_frobInner_right (Z : Mat d) : Continuous fun R : Mat d => frobInner Z R := by
  simp only [frobInner_eq_sum]
  fun_prop

theorem continuous_phiObjLOO (Z : Fin n → Mat d) (β : ℝ) (k : Fin n) :
    Continuous fun q : Mat d × ℝ => phiObjLOO Z β k q.1 q.2 := by
  unfold phiObjLOO
  have h : ∀ i, Continuous fun q : Mat d × ℝ => frobInner (Z i) q.1 :=
    fun i => (continuous_frobInner_right (Z i)).comp continuous_fst
  have h2 : Continuous fun q : Mat d × ℝ => frobInner q.1 q.1 := by
    simp only [frobInner_eq_sum]; fun_prop
  fun_prop

theorem continuous_frobInner_feature (R : Mat d) :
    Continuous fun g : Fin d → ℝ => frobInner (feature d g) R := by
  simp only [frobInner_feature, dotProduct, mulVec]
  fun_prop

theorem measurable_phiObjLOO_features {m : ℕ} (β : ℝ) (k : Fin m) (R : Mat d) (c : ℝ) :
    Measurable fun v : Fin m → Fin d → ℝ => phiObjLOO (features v) β k R c := by
  unfold phiObjLOO features
  have h : ∀ i, Continuous fun v : Fin m → Fin d → ℝ => frobInner (feature d (v i)) R :=
    fun i => (continuous_frobInner_feature R).comp (continuous_apply i)
  exact (by fun_prop : Continuous fun v : Fin m → Fin d → ℝ => 1 / (2 * (m : ℝ)) *
    ∑ i ∈ Finset.univ.erase k, (c - frobInner (feature d (v i)) R) ^ 2 +
      β * (2 / d * frobInner R R + c ^ 2)).measurable

theorem measurable_frobInner_features {m : ℕ} (k : Fin m) (R : Mat d) :
    Measurable fun v : Fin m → Fin d → ℝ => frobInner (features v k) R :=
  ((continuous_frobInner_feature R).comp (continuous_apply k)).measurable

theorem exists_countable_dense_box (D : Set (Mat d)) :
    ∃ t : Set (Mat d × ℝ), t.Countable ∧ t ⊆ D ×ˢ Set.univ ∧
      D ×ˢ (Set.univ : Set ℝ) ⊆ closure t := by
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  exact TopologicalSpace.exists_countable_dense_subset _

/-! ### The countable-union event for a fixed row `k` -/

section RowEvent

variable {m : ℕ} (k : Fin m) (D : Set (Mat d)) (β ε ρ T : ℝ) (t : Set (Mat d × ℝ))

/-- Relative `2ε`-minimality over `t`, measured at sample `v`. -/
def relMin (q : Mat d × ℝ) : Set (Fin m → Fin d → ℝ) :=
  {v | ∀ q' ∈ t, phiObjLOO (features v) β k q.1 q.2 ≤ phiObjLOO (features v) β k q'.1 q'.2 + 2 * ε}

/-- The row event `F_k = ⋃_{q ∈ t, ‖q‖_F² ≤ ρ+1} relMin q ∩ {T < |⟨W_k, q⟩|}`. -/
def rowEvent : Set (Fin m → Fin d → ℝ) :=
  ⋃ q ∈ {q ∈ t | frobInner q.1 q.1 ≤ ρ + 1},
    relMin k β ε t q ∩ {v | T < |frobInner (features v k) q.1|}

theorem measurableSet_rowEvent (ht : t.Countable) : MeasurableSet (rowEvent k β ε ρ T t) := by
  refine MeasurableSet.biUnion (ht.mono fun q hq => hq.1) fun q _ => ?_
  refine MeasurableSet.inter ?_ ?_
  · unfold relMin
    have : {v : Fin m → Fin d → ℝ | ∀ q' ∈ t, phiObjLOO (features v) β k q.1 q.2 ≤
        phiObjLOO (features v) β k q'.1 q'.2 + 2 * ε} =
        ⋂ q' ∈ t, {v | phiObjLOO (features v) β k q.1 q.2 ≤
          phiObjLOO (features v) β k q'.1 q'.2 + 2 * ε} := by
      ext v; simp
    rw [this]
    exact MeasurableSet.biInter ht fun q' _ => measurableSet_le
      (measurable_phiObjLOO_features β k q.1 q.2)
      ((measurable_phiObjLOO_features β k q'.1 q'.2).add_const _)
  · exact measurableSet_lt measurable_const (measurable_frobInner_features k q.1).abs

/-- Every bad `ε`-minimizer produces a point of the row event (threshold lowered by `1`). -/
theorem bad_subset_rowEvent (hε : 0 < ε) (hβ : 0 ≤ β) (htD : t ⊆ D ×ˢ Set.univ)
    (hcl : D ×ˢ (Set.univ : Set ℝ) ⊆ closure t) (v : Fin m → Fin d → ℝ) (R : Mat d) (c : ℝ)
    (hR : R ∈ D) (hmin : phiObjLOO (features v) β k R c ≤ phiValLOO (features v) β k D + ε)
    (hF : frobInner R R ≤ ρ) (hbig : T + 1 < |frobInner (features v k) R|) :
    v ∈ rowEvent k β ε ρ T t := by
  set Fv := fun q : Mat d × ℝ => phiObjLOO (features v) β k q.1 q.2
  have hU : IsOpen ({q : Mat d × ℝ | Fv q < Fv (R, c) + ε} ∩
      {q | |frobInner (features v k) q.1 - frobInner (features v k) R| < 1} ∩
      {q | frobInner q.1 q.1 < frobInner R R + 1}) := by
    refine ((isOpen_lt (continuous_phiObjLOO _ β k) continuous_const).inter ?_).inter ?_
    · exact isOpen_lt (((continuous_frobInner_right _).comp continuous_fst).sub
        continuous_const).abs continuous_const
    · have : Continuous fun q : Mat d × ℝ => frobInner q.1 q.1 := by
        simp only [frobInner_eq_sum]; fun_prop
      exact isOpen_lt this continuous_const
  have hp : (R, c) ∈ closure t := hcl ⟨hR, Set.mem_univ _⟩
  obtain ⟨q, ⟨⟨hq1, hq2⟩, hq3⟩, hqt⟩ :=
    mem_closure_iff.mp hp _ hU ⟨⟨by simp [Fv, hε], by simp⟩, by simp⟩
  refine Set.mem_biUnion (x := q) ⟨hqt, by simp only [Set.mem_ofPred_eq] at hq3; linarith⟩
    ⟨fun q' hq' => ?_, ?_⟩
  · have hq'D := htD hq'
    have := phiValLOO_le_phiObjLOO (features v) hβ k hq'D.1 q'.2
    simp only [Set.mem_ofPred_eq, Fv] at hq1
    linarith
  · simp only [Set.mem_ofPred_eq] at hq2 ⊢
    have := abs_sub_abs_le_abs_sub (frobInner (features v k) R) (frobInner (features v k) q.1)
    rw [abs_sub_comm] at hq2
    linarith

theorem phiObjLOO_update (v : Fin m → Fin d → ℝ) (x : Fin d → ℝ) (R : Mat d) (c : ℝ) :
    phiObjLOO (features (Function.update v k x)) β k R c = phiObjLOO (features v) β k R c := by
  unfold phiObjLOO features
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Relative minimality forces true `2ε`-minimality (density and continuity). -/
theorem relMin_le (hcl : D ×ˢ (Set.univ : Set ℝ) ⊆ closure t) {v : Fin m → Fin d → ℝ}
    {q : Mat d × ℝ} (hv : v ∈ relMin k β ε t q) {p : Mat d × ℝ} (hp : p ∈ D ×ˢ Set.univ) :
    phiObjLOO (features v) β k q.1 q.2 ≤ phiObjLOO (features v) β k p.1 p.2 + 2 * ε := by
  refine le_of_forall_pos_lt_add fun η hη => ?_
  have hU : IsOpen {q' : Mat d × ℝ | phiObjLOO (features v) β k q'.1 q'.2 <
      phiObjLOO (features v) β k p.1 p.2 + η} :=
    isOpen_lt (continuous_phiObjLOO _ β k) continuous_const
  obtain ⟨q', hq'U, hq't⟩ := mem_closure_iff.mp (hcl hp) _ hU (by simp [hη])
  have := hv q' hq't
  simp only [Set.mem_ofPred_eq] at hq'U
  linarith

/-- Diameter of the relative minimizers (strong convexity on the convex box). -/
theorem relMin_diam {a b : ℝ} (hβ : 0 < β) (hd : 0 < d) (htD : t ⊆ lowerBox d a b ×ˢ Set.univ)
    (hcl : lowerBox d a b ×ˢ (Set.univ : Set ℝ) ⊆ closure t) {v : Fin m → Fin d → ℝ}
    {q q₀ : Mat d × ℝ} (hq : q ∈ t) (hq₀ : q₀ ∈ t) (hv : v ∈ relMin k β ε t q)
    (hv₀ : v ∈ relMin k β ε t q₀) :
    frobInner (q.1 - q₀.1) (q.1 - q₀.1) ≤ 4 * ε * d / β := by
  have hmid : ((1 / 2 : ℝ) • (q.1 + q₀.1), (q.2 + q₀.2) / 2) ∈ lowerBox d a b ×ˢ Set.univ :=
    ⟨lowerBox_mid (htD hq).1 (htD hq₀).1, Set.mem_univ _⟩
  have h1 := relMin_le k (lowerBox d a b) β ε t hcl hv hmid
  have h2 := relMin_le k (lowerBox d a b) β ε t hcl hv₀ hmid
  have h3 := phiObjLOO_mid (features v) (β := β) k q.1 q₀.1 q.2 q₀.2
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hF := frobInner_self_nonneg (q.1 - q₀.1)
  have hc := sq_nonneg (q.2 - q₀.2)
  rw [le_div_iff₀ hβ]
  have : β * (2 / d * frobInner (q.1 - q₀.1) (q.1 - q₀.1)) ≤ 8 * ε := by nlinarith
  rw [show β * (2 / d * frobInner (q.1 - q₀.1) (q.1 - q₀.1)) =
    2 * (frobInner (q.1 - q₀.1) (q.1 - q₀.1) * β) / d by ring, div_le_iff₀ hd'] at this
  linarith

end RowEvent

/-! ### Fubini over one row -/

theorem stdGaussianSample_le_of_sections {m : ℕ} (k : Fin (m + 1))
    {F : Set (Fin (m + 1) → Fin d → ℝ)} (hF : MeasurableSet F) {p : ℝ≥0∞}
    (hsec : ∀ v₀ : Fin (m + 1) → Fin d → ℝ,
      stdGaussianPoint d {x | Function.update v₀ k x ∈ F} ≤ p) :
    stdGaussianSample d (m + 1) F ≤ p := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin d → ℝ) k
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => stdGaussianPoint d) k
  have h1 : stdGaussianSample d (m + 1) F =
      ((stdGaussianPoint d).prod (Measure.pi fun _ : Fin m => stdGaussianPoint d))
        (e.symm ⁻¹' F) := by
    exact ((MeasurePreserving.symm e hmp).measure_preimage hF.nullMeasurableSet).symm
  rw [h1, Measure.prod_apply_symm (e.symm.measurable hF)]
  calc ∫⁻ y, stdGaussianPoint d ((fun x => (x, y)) ⁻¹' (e.symm ⁻¹' F))
          ∂(Measure.pi fun _ : Fin m => stdGaussianPoint d)
      ≤ ∫⁻ _y, p ∂(Measure.pi fun _ : Fin m => stdGaussianPoint d) := by
        refine lintegral_mono fun y => ?_
        have : (fun x => (x, y)) ⁻¹' (e.symm ⁻¹' F) =
            {x | Function.update (k.insertNth (0 : Fin d → ℝ) y) k x ∈ F} := by
          ext x
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, e,
            MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.update_insertNth]
          rfl
        rw [this]; exact hsec _
    _ = p := by simp

/-! ### Section bound -/

theorem norm_sq_event_subset {d : ℕ} :
    {x : Fin d → ℝ | ¬ x ⬝ᵥ x ≤ 2 * d} ⊆
      {x | 2 * Real.sqrt (frobInner (1 : Mat d) 1) * Real.sqrt (d / 8) + 2 * 1 * (d / 8) <
        |x ⬝ᵥ ((1 : Mat d) *ᵥ x) - (1 : Mat d).trace|} := by
  intro x hx
  simp only [Set.mem_ofPred_eq, not_le] at hx ⊢
  rw [frobInner_one_one, one_mulVec, trace_one, Fintype.card_fin]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : Real.sqrt d * Real.sqrt (d / 8) ≤ 3 / 8 * d := by
    rw [← Real.sqrt_mul hd0]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  rw [abs_of_pos (by linarith)]
  nlinarith

theorem section_bound {m : ℕ} (k : Fin m) {a b β ε ρ T x₁ : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hβ : 0 < β) (hx₁ : 0 ≤ x₁) (t : Set (Mat d × ℝ))
    (htD : t ⊆ lowerBox d a b ×ˢ Set.univ)
    (hcl : lowerBox d a b ×ˢ (Set.univ : Set ℝ) ⊆ closure t)
    (hT : (2 * Real.sqrt (ρ + 1) * Real.sqrt x₁ + 2 * b * x₁) / Real.sqrt d +
      (2 * d + Real.sqrt d) * Real.sqrt (4 * ε * d / β) / Real.sqrt d ≤ T)
    (v₀ : Fin m → Fin d → ℝ) :
    stdGaussianPoint d {x | Function.update v₀ k x ∈ rowEvent k β ε ρ T t} ≤
      ENNReal.ofReal (2 * Real.exp (-x₁)) + ENNReal.ofReal (2 * Real.exp (-(d / 8 : ℝ))) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hinv : ∀ (x : Fin d → ℝ) (q : Mat d × ℝ),
      Function.update v₀ k x ∈ relMin k β ε t q ↔ v₀ ∈ relMin k β ε t q := by
    intro x q; simp only [relMin, Set.mem_ofPred_eq, phiObjLOO_update]
  have hfeat : ∀ x : Fin d → ℝ, features (Function.update v₀ k x) k = feature d x := by
    intro x; simp [features]
  by_cases hne : ∃ q₀ ∈ t, frobInner q₀.1 q₀.1 ≤ ρ + 1 ∧ v₀ ∈ relMin k β ε t q₀
  · obtain ⟨q₀, hq₀t, hq₀F, hq₀v⟩ := hne
    set thr₀ := 2 * Real.sqrt (frobInner q₀.1 q₀.1) * Real.sqrt x₁ + 2 * b * x₁
    have hsub : {x | Function.update v₀ k x ∈ rowEvent k β ε ρ T t} ⊆
        {g | thr₀ < |g ⬝ᵥ (q₀.1 *ᵥ g) - q₀.1.trace|} ∪
        {x | 2 * Real.sqrt (frobInner (1 : Mat d) 1) * Real.sqrt (d / 8) + 2 * 1 * (d / 8) <
          |x ⬝ᵥ ((1 : Mat d) *ᵥ x) - (1 : Mat d).trace|} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, rowEvent, Set.mem_iUnion, Set.mem_inter_iff,
        exists_prop] at hx
      obtain ⟨q, ⟨hqt, _⟩, hrel, hbig⟩ := hx
      rw [hinv] at hrel
      rw [hfeat] at hbig
      by_cases hxx : x ⬝ᵥ x ≤ 2 * d
      · left
        have hdiam := relMin_diam k β ε t hβ hd htD hcl hqt hq₀t hrel hq₀v
        have hdiff := abs_frobInner_feature_le hd x (q.1 - q₀.1)
        have hsq : Real.sqrt (frobInner (q.1 - q₀.1) (q.1 - q₀.1)) ≤ Real.sqrt (4 * ε * d / β) :=
          Real.sqrt_le_sqrt hdiam
        have hxs : 0 ≤ x ⬝ᵥ x + Real.sqrt d := by have := dot_self_nonneg x; positivity
        have hdiff' : |frobInner (feature d x) (q.1 - q₀.1)| ≤
            (2 * d + Real.sqrt d) * Real.sqrt (4 * ε * d / β) / Real.sqrt d := by
          refine hdiff.trans (div_le_div_of_nonneg_right ?_ hsd.le)
          exact mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by positivity)
        rw [frobInner_sub_right] at hdiff'
        have hq0 : thr₀ / Real.sqrt d < |frobInner (feature d x) q₀.1| := by
          have hthr : thr₀ ≤ 2 * Real.sqrt (ρ + 1) * Real.sqrt x₁ + 2 * b * x₁ := by
            have := Real.sqrt_le_sqrt hq₀F
            have := Real.sqrt_nonneg x₁
            simp only [thr₀]; nlinarith
          have := abs_sub_abs_le_abs_sub (frobInner (feature d x) q.1)
            (frobInner (feature d x) q₀.1)
          have h' : thr₀ / Real.sqrt d ≤
              (2 * Real.sqrt (ρ + 1) * Real.sqrt x₁ + 2 * b * x₁) / Real.sqrt d :=
            div_le_div_of_nonneg_right hthr hsd.le
          linarith
        simp only [Set.mem_ofPred_eq]
        rw [frobInner_feature, abs_mul, abs_inv, abs_of_pos hsd, div_lt_iff₀ hsd] at hq0
        rw [inv_mul_eq_div, div_mul_cancel₀ _ hsd.ne'] at hq0
        exact hq0
      · right; exact norm_sq_event_subset hxx
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · exact stdGaussianPoint_quadForm_two_sided q₀.1
        (qfBound_of_lowerBox ha (htD hq₀t).1) hb hx₁
    · have := stdGaussianPoint_quadForm_two_sided (1 : Mat d) (r := 1) (x := (d : ℝ) / 8)
        ⟨isSymm_one, fun y => by rw [one_mulVec, abs_of_nonneg (dot_self_nonneg y)]; linarith⟩
        zero_le_one (by positivity)
      simpa [neg_div] using this
  · have : {x | Function.update v₀ k x ∈ rowEvent k β ε ρ T t} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, rowEvent, Set.mem_iUnion, Set.mem_inter_iff, exists_prop,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨q, ⟨hqt, hqF⟩, hrel, _⟩
      rw [hinv] at hrel
      exact hne ⟨q, hqt, hqF, hrel⟩
    rw [this, measure_empty]; exact zero_le

/-! ### Failure probability of the leave-one-out chaos event -/

theorem looChaos_failure_le {m : ℕ} {a b β ε ρ M x₁ : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hβ : 0 < β) (hε : 0 < ε) (hx₁ : 0 ≤ x₁)
    (hT : (2 * Real.sqrt (ρ + 1) * Real.sqrt x₁ + 2 * b * x₁) / Real.sqrt d +
      (2 * d + Real.sqrt d) * Real.sqrt (4 * ε * d / β) / Real.sqrt d ≤ M - 1) :
    stdGaussianSample d m {v | ¬ LOOChaosGood β ε ρ M (lowerBox d a b) v} ≤
      m * (ENNReal.ofReal (2 * Real.exp (-x₁)) +
        ENNReal.ofReal (2 * Real.exp (-(d / 8 : ℝ)))) := by
  obtain ⟨t, htc, htD, hcl⟩ := exists_countable_dense_box (lowerBox d a b)
  have hsub : {v : Fin m → Fin d → ℝ | ¬ LOOChaosGood β ε ρ M (lowerBox d a b) v} ⊆
      ⋃ k, rowEvent k β ε ρ (M - 1) t := by
    intro v hv
    simp only [Set.mem_ofPred_eq, LOOChaosGood, not_forall, not_le] at hv
    obtain ⟨k, R, c, hR, hmin, hF, hbig⟩ := hv
    exact Set.mem_iUnion.mpr ⟨k, bad_subset_rowEvent k (lowerBox d a b) β ε ρ (M - 1) t hε
      hβ.le htD hcl v R c hR hmin hF (by linarith)⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  rcases m with _ | m
  · simp
  · calc ∑ k : Fin (m + 1), stdGaussianSample d (m + 1) (rowEvent k β ε ρ (M - 1) t)
        ≤ ∑ _k : Fin (m + 1), (ENNReal.ofReal (2 * Real.exp (-x₁)) +
            ENNReal.ofReal (2 * Real.exp (-(d / 8 : ℝ)))) :=
          Finset.sum_le_sum fun k _ => stdGaussianSample_le_of_sections k
            (measurableSet_rowEvent k β ε ρ (M - 1) t htc)
            (section_bound k hd ha hb hβ hx₁ t htD hcl hT)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Scalar rates and the discharged hypothesis -/

theorem eventually_sqrt_logScale_le {K : ℝ} (hK : 0 < K) :
    ∀ᶠ d : ℕ in atTop, Real.sqrt (logScale d) ≤ fK K d * Real.sqrt d := by
  filter_upwards [(tendsto_logScale_rpow_div_rpow (a := 3 / 7) (by norm_num) (1 / 7)).eventually_le_const
    hK, eventually_ge_atTop 1] with d hd hd1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hL := logScale_pos d
  have hp : 0 < (d : ℝ) ^ (3 / 7 : ℝ) := Real.rpow_pos_of_pos hd0 _
  rw [div_le_iff₀ hp] at hd
  have e1 : Real.sqrt (logScale d) = logScale d ^ (1 / 7 : ℝ) * logScale d ^ (5 / 14 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL]; norm_num
  have e2 : fK K d * Real.sqrt d = K * (d : ℝ) ^ (3 / 7 : ℝ) * logScale d ^ (5 / 14 : ℝ) := by
    unfold fK slack
    rw [Real.sqrt_eq_rpow]
    have : (d : ℝ) ^ (3 / 7 : ℝ) = (d : ℝ) ^ (-(1 / 14) : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hd0]; norm_num
    rw [this]; ring
  rw [e1, e2]
  have h5 : 0 ≤ logScale d ^ (5 / 14 : ℝ) := (Real.rpow_pos_of_pos hL _).le
  nlinarith [mul_le_mul_of_nonneg_right hd h5]

theorem tendsto_looChaos_rate (m : ℕ → ℕ)
    (hm : ∀ᶠ d : ℕ in atTop, (m d : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 10) :
    Tendsto (fun d : ℕ => (m d : ℝ≥0∞) * (ENNReal.ofReal (2 * Real.exp (-(3 * Real.log d))) +
      ENNReal.ofReal (2 * Real.exp (-(d / 8 : ℝ))))) atTop (𝓝 0) := by
  have hexp : Tendsto (fun d : ℕ => ((d : ℝ) / 8) ^ 2 * Real.exp (-((d : ℝ) / 8))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  have hinv : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun d : ℕ => 3 / 10 * (2 * (d : ℝ)⁻¹ +
      128 * (((d : ℝ) / 8) ^ 2 * Real.exp (-((d : ℝ) / 8))))) atTop (𝓝 0) := by
    simpa using ((hinv.const_mul 2).add (hexp.const_mul 128)).const_mul (3 / 10)
  have hr : Tendsto (fun d : ℕ => (m d : ℝ) * (2 * Real.exp (-(3 * Real.log d)) +
      2 * Real.exp (-(d / 8 : ℝ)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun d => by positivity) ?_
    filter_upwards [hm, eventually_ge_atTop 1] with d hmd hd1
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have e3 : Real.exp (-(3 * Real.log d)) = ((d : ℝ) ^ 3)⁻¹ := by
      rw [Real.exp_neg, show 3 * Real.log d = ((3 : ℕ) : ℝ) * Real.log d by norm_num,
        Real.exp_nat_mul, Real.exp_log hd0]
    rw [e3]
    have he := Real.exp_pos (-((d : ℝ) / 8))
    have hm0 : (0 : ℝ) ≤ m d := Nat.cast_nonneg _
    have h1 : (m d : ℝ) * (2 * ((d : ℝ) ^ 3)⁻¹) ≤ 3 / 10 * (2 * (d : ℝ)⁻¹) := by
      rw [show (3 / 10 : ℝ) * (2 * (d : ℝ)⁻¹) = 3 * (d : ℝ) ^ 2 / 10 * (2 * ((d : ℝ) ^ 3)⁻¹) by
        field_simp]
      exact mul_le_mul_of_nonneg_right hmd (by positivity)
    have h2 : (m d : ℝ) * (2 * Real.exp (-((d : ℝ) / 8))) ≤
        3 / 10 * (128 * (((d : ℝ) / 8) ^ 2 * Real.exp (-((d : ℝ) / 8)))) := by
      have : 3 / 10 * (128 * (((d : ℝ) / 8) ^ 2 * Real.exp (-((d : ℝ) / 8)))) =
          3 * (d : ℝ) ^ 2 / 10 * (2 * Real.exp (-((d : ℝ) / 8))) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hmd (by positivity)
    rw [mul_add, mul_add]
    linarith
  have := (ENNReal.continuous_ofReal.tendsto 0).comp hr
  rw [ENNReal.ofReal_zero] at this
  refine this.congr' ?_
  filter_upwards with d
  simp only [Function.comp]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **`LOOHansonWrightHyp` discharged** for the lower parameters and every `K > 0`. -/
theorem looHansonWrightHyp_lowerK {K : ℝ} (hK : 0 < K) :
    LOOHansonWrightHyp (mMinus (fK K)) betaL (lowerEpsK K) (lowerBoxK K) := by
  intro A hA
  set M : ℝ := 2 * Real.sqrt 3 * Real.sqrt (A + 1) + 14700 + 8 with hMdef
  refine ⟨M, by positivity, ?_⟩
  have hmem := eventually_mMinus_mem (tendsto_fK K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_looChaos_rate (mMinus (fK K)) (hmem.mono fun d h => h.2))
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hmem, eventually_ge_atTop 1, eventually_sqrt_logScale_le hK] with d hm hd1 hfL
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd : 0 < d := by omega
  have hf := fK_pos hK hd1
  have hb := betaL_pos hd1
  have hL := one_le_logScale d
  have hlog0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
  have hlogL : Real.log d ≤ logScale d := by rw [logScale_eq_one_add hd1]; linarith
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsL : 1 ≤ Real.sqrt (logScale d) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL
  have hm1 : (d : ℝ) ^ 2 / 5 ≤ (mMinus (fK K) d : ℝ) + 1 := by linarith [hm.1]
  refine looChaos_failure_le hd (by positivity) (by positivity) hb
    (div_pos hb (by positivity)) (by positivity) ?_
  -- the threshold inequality
  set L := logScale d
  set m := (mMinus (fK K) d : ℝ)
  set f := fK K d
  have t1 : 2 * Real.sqrt (A * d + 1) * Real.sqrt (3 * Real.log d) / Real.sqrt d ≤
      2 * Real.sqrt 3 * Real.sqrt (A + 1) * Real.sqrt L := by
    rw [div_le_iff₀ hsd]
    have e1 : Real.sqrt (A * d + 1) ≤ Real.sqrt (A + 1) * Real.sqrt d := by
      have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt (by nlinarith)
    have e2 : Real.sqrt (3 * Real.log d) ≤ Real.sqrt 3 * Real.sqrt L := by
      rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
    have := mul_le_mul e1 e2 (Real.sqrt_nonneg _) (by positivity)
    nlinarith [Real.sqrt_nonneg (A * d + 1), Real.sqrt_nonneg (3 * Real.log d)]
  have t2 : 2 * (2450 / f) * (3 * Real.log d) / Real.sqrt d ≤ 14700 * Real.sqrt L := by
    rw [div_le_iff₀ hsd]
    have hLsq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt (by linarith)).symm
    have key : Real.log d ≤ Real.sqrt L * (f * Real.sqrt d) := by
      calc Real.log d ≤ L := hlogL
        _ = Real.sqrt L * Real.sqrt L := hLsq
        _ ≤ Real.sqrt L * (f * Real.sqrt d) :=
            mul_le_mul_of_nonneg_left hfL (Real.sqrt_nonneg _)
    rw [show 2 * (2450 / f) * (3 * Real.log d) = 14700 * Real.log d / f by ring,
      div_le_iff₀ hf]
    nlinarith
  have t3 : (2 * d + Real.sqrt d) * Real.sqrt (4 * lowerEpsK K d * d / betaL d) /
      Real.sqrt d ≤ 7 := by
    have he : 4 * lowerEpsK K d * d / betaL d = d / (m + 1) := by
      unfold lowerEpsK
      rw [show ((mMinus (fK K) d : ℕ) : ℝ) = m from rfl]
      field_simp
    rw [he]
    have h5 : d / (m + 1) ≤ 5 / d := by
      rw [div_le_div_iff₀ (by positivity) hd0]; nlinarith [hm1]
    have hs5 : Real.sqrt (d / (m + 1)) ≤ Real.sqrt 5 / Real.sqrt d := by
      rw [← Real.sqrt_div (by norm_num)]; exact Real.sqrt_le_sqrt h5
    have hsdd : Real.sqrt d ≤ d := by
      have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      rw [Real.sqrt_le_left hd0.le]; nlinarith
    have h5' : Real.sqrt 5 ≤ 7 / 3 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [div_le_iff₀ hsd]
    calc (2 * d + Real.sqrt d) * Real.sqrt (d / (m + 1))
        ≤ (2 * d + Real.sqrt d) * (Real.sqrt 5 / Real.sqrt d) :=
          mul_le_mul_of_nonneg_left hs5 (by positivity)
      _ = (2 * d + Real.sqrt d) / Real.sqrt d * Real.sqrt 5 := by ring
      _ ≤ (3 * d) / Real.sqrt d * (7 / 3) := by
          apply mul_le_mul _ h5' (Real.sqrt_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right (by linarith) hsd.le
      _ = 7 * Real.sqrt d := by
          rw [show 3 * (d : ℝ) / Real.sqrt d * (7 / 3) = 7 * ((d : ℝ) / Real.sqrt d) by ring,
            Real.div_sqrt]
  have hsplit : (2 * Real.sqrt (A * d + 1) * Real.sqrt (3 * Real.log d) +
      2 * (2450 / f) * (3 * Real.log d)) / Real.sqrt d =
      2 * Real.sqrt (A * d + 1) * Real.sqrt (3 * Real.log d) / Real.sqrt d +
      2 * (2450 / f) * (3 * Real.log d) / Real.sqrt d := add_div _ _ _
  rw [hsplit]
  have hMs : M * Real.sqrt L = (2 * Real.sqrt 3 * Real.sqrt (A + 1) + 14700) * Real.sqrt L +
      8 * Real.sqrt L := by rw [hMdef]; ring
  nlinarith

end EllipsoidFitting.TighterWindow
