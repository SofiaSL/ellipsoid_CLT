import Mathlib
import tighter.exactification

/-!
# Deterministic residual facts

The deterministic parts of the leave-one-out residual argument (handoff item `LOO_RESIDUAL`):

* `phiObj`, `phiObjLOO`: the ridge-regularized squared-loss objective
  `Φ(R, c; β) = (1/(2n)) ∑ᵢ (c − ⟨Zᵢ, R⟩)² + β((2/d)‖R‖_F² + c²)` and its leave-one-out version
  (term `k` removed, same `1/(2n)` normalization).
* `phiObjLOO_le`: removing a nonnegative loss term cannot increase the objective, pointwise;
  `phiValLOO_le`: hence the same for the infima over a nonempty domain.
* `ridge_le_of_phiObj_le`: an objective value `≤ M` with `β > 0` bounds
  `(2/d)‖R‖_F² + c² ≤ M / β`.
* Centering: `centerMap_sub_const` (centering kills constants), `sum_sq_centerMap_le`
  (`‖P_{1⊥} y‖₂ ≤ ‖y‖₂`), `abs_centerMap_le` (`‖P_{1⊥} y‖_∞ ≤ 2 ‖y‖_∞`).
* `residual_*`: for the residual `y = −A_W R̂`, both bounds hold relative to the uncentered
  residuals `⟨Wᵢ, R̂⟩ − ĉ`, for every `ĉ`.

The probabilistic part (Hanson–Wright conditioned on the leave-one-out optimizer) is not here.
-/

open Matrix
open scoped BigOperators

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d n : ℕ}

/-! ### Objective and leave-one-out objective -/

/-- `Φ_Z(R, c; β) = (1/(2n)) ∑ᵢ (c − ⟨Zᵢ, R⟩)² + β((2/d)‖R‖_F² + c²)`. -/
noncomputable def phiObj (Z : Fin n → Mat d) (β : ℝ) (R : Mat d) (c : ℝ) : ℝ :=
  (1 / (2 * n)) * ∑ i, (c - frobInner (Z i) R) ^ 2 + β * ((2 / d) * frobInner R R + c ^ 2)

/-- Leave-one-out objective: the term `k` is removed, the normalization `1/(2n)` is kept. -/
noncomputable def phiObjLOO (Z : Fin n → Mat d) (β : ℝ) (k : Fin n) (R : Mat d) (c : ℝ) : ℝ :=
  (1 / (2 * n)) * ∑ i ∈ Finset.univ.erase k, (c - frobInner (Z i) R) ^ 2 +
    β * ((2 / d) * frobInner R R + c ^ 2)

theorem ridge_nonneg (R : Mat d) (c : ℝ) : 0 ≤ (2 / d) * frobInner R R + c ^ 2 :=
  add_nonneg (mul_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg d)) (frobInner_self_nonneg R))
    (sq_nonneg c)

theorem phiObjLOO_nonneg (Z : Fin n → Mat d) {β : ℝ} (hβ : 0 ≤ β) (k : Fin n) (R : Mat d)
    (c : ℝ) : 0 ≤ phiObjLOO Z β k R c :=
  add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg hβ (ridge_nonneg R c))

theorem phiObj_nonneg (Z : Fin n → Mat d) {β : ℝ} (hβ : 0 ≤ β) (R : Mat d) (c : ℝ) :
    0 ≤ phiObj Z β R c :=
  add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg hβ (ridge_nonneg R c))

/-- Removing one nonnegative loss term does not increase the objective (pointwise). -/
theorem phiObjLOO_le (Z : Fin n → Mat d) (β : ℝ) (k : Fin n) (R : Mat d) (c : ℝ) :
    phiObjLOO Z β k R c ≤ phiObj Z β R c := by
  unfold phiObjLOO phiObj
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k Finset.univ)
    fun i _ _ => sq_nonneg (c - frobInner (Z i) R)
  have hp : (0 : ℝ) ≤ 1 / (2 * n) := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left h hp) le_rfl

/-- The optimal value over a domain `D` (as a real infimum over `D × ℝ`). -/
noncomputable def phiVal (Z : Fin n → Mat d) (β : ℝ) (D : Set (Mat d)) : ℝ :=
  ⨅ p : D × ℝ, phiObj Z β p.1 p.2

/-- The leave-one-out optimal value over `D`. -/
noncomputable def phiValLOO (Z : Fin n → Mat d) (β : ℝ) (k : Fin n) (D : Set (Mat d)) : ℝ :=
  ⨅ p : D × ℝ, phiObjLOO Z β k p.1 p.2

/-- The leave-one-out optimal value is at most the full optimal value. -/
theorem phiValLOO_le (Z : Fin n → Mat d) {β : ℝ} (hβ : 0 ≤ β) (k : Fin n) {D : Set (Mat d)}
    (hD : D.Nonempty) : phiValLOO Z β k D ≤ phiVal Z β D := by
  have : Nonempty D := hD.to_subtype
  refine ciInf_mono ⟨0, ?_⟩ fun p => phiObjLOO_le Z β k p.1 p.2
  rintro _ ⟨p, rfl⟩
  exact phiObjLOO_nonneg Z hβ k p.1 p.2

/-- Any value of the objective is an upper bound for the optimal value. -/
theorem phiVal_le_phiObj (Z : Fin n → Mat d) {β : ℝ} (hβ : 0 ≤ β) {D : Set (Mat d)}
    {R : Mat d} (hR : R ∈ D) (c : ℝ) : phiVal Z β D ≤ phiObj Z β R c := by
  unfold phiVal
  have hb : BddBelow (Set.range fun p : D × ℝ => phiObj Z β p.1 p.2) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact phiObj_nonneg Z hβ p.1 p.2
  exact ciInf_le hb ((⟨R, hR⟩ : D), c)

/-- An objective value `≤ M` with `β > 0` bounds the ridge term: `(2/d)‖R‖_F² + c² ≤ M / β`. -/
theorem ridge_le_of_phiObjLOO_le (Z : Fin n → Mat d) {β : ℝ} (hβ : 0 < β) (k : Fin n)
    {R : Mat d} {c M : ℝ} (h : phiObjLOO Z β k R c ≤ M) :
    (2 / d) * frobInner R R + c ^ 2 ≤ M / β := by
  rw [le_div_iff₀ hβ]
  have h1 : 0 ≤ (1 / (2 * (n : ℝ))) * ∑ i ∈ Finset.univ.erase k, (c - frobInner (Z i) R) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold phiObjLOO at h
  nlinarith

theorem ridge_le_of_phiObj_le (Z : Fin n → Mat d) {β : ℝ} (hβ : 0 < β)
    {R : Mat d} {c M : ℝ} (h : phiObj Z β R c ≤ M) :
    (2 / d) * frobInner R R + c ^ 2 ≤ M / β := by
  rw [le_div_iff₀ hβ]
  have h1 : 0 ≤ (1 / (2 * (n : ℝ))) * ∑ i, (c - frobInner (Z i) R) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  unfold phiObj at h
  nlinarith

/-- Consequence for `d > 0`: `‖R‖_F² ≤ (d/2) M/β` and `c² ≤ M/β`. -/
theorem frob_sq_le_and_sq_le_of_ridge (hd : 0 < d) {R : Mat d} {c B : ℝ}
    (h : (2 / d) * frobInner R R + c ^ 2 ≤ B) :
    frobInner R R ≤ (d / 2) * B ∧ c ^ 2 ≤ B := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hF := frobInner_self_nonneg R
  have hc := sq_nonneg c
  constructor
  · have : (2 / d) * frobInner R R ≤ B := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hd'] at this
    nlinarith
  · have : 0 ≤ (2 / d) * frobInner R R := mul_nonneg (by positivity) hF
    linarith

/-! ### Centering bounds -/

/-- Centering kills constants. -/
theorem centerMap_sub_const (y : Fin n → ℝ) (c : ℝ) :
    centerMap n (fun i => y i - c) = centerMap n y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · funext i; exact i.elim0
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  funext i
  simp only [centerMap_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- `‖P_{1⊥} y‖₂² ≤ ‖y‖₂²`. -/
theorem sum_sq_centerMap_le (y : Fin n → ℝ) : ∑ i, (centerMap n y i) ^ 2 ≤ ∑ i, y i ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set μ := (∑ j, y j) / n with hμ
  have hs : ∑ j, y j = n * μ := by rw [hμ]; field_simp
  have : ∑ i, (centerMap n y i) ^ 2 = ∑ i, y i ^ 2 - n * μ ^ 2 := by
    simp only [centerMap_apply, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, hs]
    field_simp
    ring
  rw [this]
  nlinarith [sq_nonneg μ]

/-- `‖P_{1⊥} y‖_∞ ≤ 2 ‖y‖_∞`. -/
theorem abs_centerMap_le {y : Fin n → ℝ} {B : ℝ} (hB : ∀ j, |y j| ≤ B) (i : Fin n) :
    |centerMap n y i| ≤ 2 * B := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact i.elim0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hmean : |(∑ j, y j) / n| ≤ B := by
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    calc |∑ j, y j| ≤ ∑ j, |y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, B := Finset.sum_le_sum fun j _ => hB j
      _ = B * n := by simp [mul_comm]
  rw [centerMap_apply]
  calc |y i - (∑ j, y j) / n| ≤ |y i| + |(∑ j, y j) / n| := abs_sub _ _
    _ ≤ B + B := add_le_add (hB i) hmean
    _ = 2 * B := by ring

/-! ### The residual `y = −A_W R̂` -/

/-- `−A_Z R̂ = −P_{1⊥}(⟨Zᵢ, R̂⟩ − ĉ)ᵢ` for every `ĉ`. -/
theorem neg_centeredMap_eq (Z : Fin n → Mat d) (R : Mat d) (c : ℝ) :
    -centeredMap Z R = -centerMap n (fun i => frobInner (Z i) R - c) := by
  rw [centerMap_sub_const]
  rfl

/-- `‖−A_Z R̂‖₂² ≤ ∑ᵢ (⟨Zᵢ, R̂⟩ − ĉ)²`. -/
theorem residual_sum_sq_le (Z : Fin n → Mat d) (R : Mat d) (c : ℝ) :
    ∑ i, ((-centeredMap Z R) i) ^ 2 ≤ ∑ i, (frobInner (Z i) R - c) ^ 2 := by
  rw [neg_centeredMap_eq Z R c]
  simp only [Pi.neg_apply, neg_sq]
  exact sum_sq_centerMap_le _

/-- `‖−A_Z R̂‖_∞ ≤ 2 maxᵢ |⟨Zᵢ, R̂⟩ − ĉ|`. -/
theorem residual_abs_le (Z : Fin n → Mat d) (R : Mat d) (c : ℝ) {B : ℝ}
    (hB : ∀ j, |frobInner (Z j) R - c| ≤ B) (i : Fin n) :
    |(-centeredMap Z R) i| ≤ 2 * B := by
  rw [neg_centeredMap_eq Z R c, Pi.neg_apply, abs_neg]
  exact abs_centerMap_le hB i

end EllipsoidFitting.TighterWindow
