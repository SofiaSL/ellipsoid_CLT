import Mathlib
import tighter.small_ball
import tighter.gaussian_spectral

/-!
# The uniform `L¹` deviation event (`SmallBallDeviation`): deterministic ingredients

* `abs_frobPair_le_of_QFBound`: trace duality `|⟨M, R⟩| ≤ r Tr R` for `R ⪰ 0` and
  `QFBound M r`.
* `sum_sq_sum_sgn`, `sum_abs_sum_sgn_le`: the Rademacher sums
  `∑_ε (∑ᵢ εᵢ)² = 2ⁿ n` and `∑_ε |∑ᵢ εᵢ| ≤ 2ⁿ √n`.
* `contraction_abs_linear`: the pointwise bound after contraction, for a finite family
  `(Rₖ, bₖ)` with `Rₖ ⪰ 0`, `Tr Rₖ ≤ τ`, `|bₖ| ≤ 1`.
-/

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d : ℕ}

/-! ### Trace duality -/

theorem entry_eq_sum_eigen {R : SqMat d} (hR : R.IsHermitian) (i j : Fin d) :
    R i j = ∑ k, eigU hR i k * hR.eigenvalues k * eigU hR j k := by
  have h := congrFun (congrFun (eq_specMat_eigenvalues hR) i) j
  rw [h]
  simp [specMat, Matrix.mul_apply, Matrix.diagonal_apply]

theorem frobPair_eq_sum_eigen {R : SqMat d} (hR : R.IsHermitian) (M : SqMat d) :
    frobPair M R = ∑ k, hR.eigenvalues k *
      ((fun i => eigU hR i k) ⬝ᵥ (M *ᵥ fun i => eigU hR i k)) := by
  set U := eigU hR
  set l := hR.eigenvalues
  calc frobPair M R = ∑ i, ∑ j, ∑ k, l k * (U i k * (M i j * U j k)) := by
        rw [frobPair_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [entry_eq_sum_eigen hR i j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i, ∑ k, ∑ j, l k * (U i k * (M i j * U j k)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, l k * (U i k * (M i j * U j k)) := Finset.sum_comm
    _ = _ := by
        simp only [dotProduct, mulVec, Finset.mul_sum]

theorem unit_col_eigU {R : SqMat d} (hR : R.IsHermitian) (k : Fin d) :
    (fun i => eigU hR i k) ⬝ᵥ (fun i => eigU hR i k) = 1 := by
  have h := congrFun (congrFun (eigU_transpose_mul hR) k) k
  simpa [Matrix.mul_apply, dotProduct] using h

/-- **Trace duality.** For `R ⪰ 0` and `QFBound M r`: `|⟨M, R⟩| ≤ r Tr R`. -/
theorem abs_frobPair_le_of_QFBound {R M : SqMat d} (hR : R.PosSemidef) {r : ℝ}
    (hM : QFBound M r) : |frobPair M R| ≤ r * R.trace := by
  have hH := hR.isHermitian
  have htr : R.trace = ∑ k, hH.eigenvalues k := by
    rw [hH.trace_eq_sum_eigenvalues]; simp
  rw [frobPair_eq_sum_eigen hH, htr, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (hR.eigenvalues_nonneg k)]
  have := hM.2 (fun i => eigU hH i k)
  rw [unit_col_eigU, mul_one] at this
  calc hH.eigenvalues k * |(fun i => eigU hH i k) ⬝ᵥ (M *ᵥ fun i => eigU hH i k)|
      ≤ hH.eigenvalues k * r := mul_le_mul_of_nonneg_left this (hR.eigenvalues_nonneg k)
    _ = r * hH.eigenvalues k := by ring

theorem frobPair_smul_left (c : ℝ) (z R : SqMat d) : frobPair (c • z) R = c * frobPair z R := by
  simp only [frobPair_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem frobPair_sum_left {ι : Type*} (s : Finset ι) (z : ι → SqMat d) (R : SqMat d) :
    frobPair (∑ i ∈ s, z i) R = ∑ i ∈ s, frobPair (z i) R := by
  simp only [frobPair_apply, Matrix.sum_apply, Finset.sum_mul]
  calc ∑ x : Fin d, ∑ y : Fin d, ∑ i ∈ s, z i x y * R x y
      = ∑ x : Fin d, ∑ i ∈ s, ∑ y : Fin d, z i x y * R x y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-! ### Rademacher sums -/

theorem sgn_not (b : Bool) : sgn (!b) = - sgn b := by cases b <;> simp [sgn]

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

/-- `∑_ε sgn εᵢ sgn εⱼ = 0` for `i ≠ j`. -/
theorem sum_sgn_mul_sgn {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∑ ε : Fin n → Bool, sgn (ε i) * sgn (ε j) = 0 := by
  classical
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun ε => Function.update ε i (!ε i), fun ε => Function.update ε i (!ε i),
      fun ε => by funext k; by_cases hk : k = i <;> simp [hk, Function.update],
      fun ε => by funext k; by_cases hk : k = i <;> simp [hk, Function.update]⟩
  have h := e.sum_comp (fun ε => sgn (ε i) * sgn (ε j))
  have h2 : ∀ ε : Fin n → Bool, sgn (e ε i) * sgn (e ε j) = -(sgn (ε i) * sgn (ε j)) := by
    intro ε
    simp only [e, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hij.symm,
      sgn_not]
    ring
  simp_rw [h2, Finset.sum_neg_distrib] at h
  linarith

theorem sum_sq_sum_sgn (n : ℕ) :
    ∑ ε : Fin n → Bool, (∑ i, sgn (ε i)) ^ 2 = 2 ^ n * n := by
  classical
  have hexp : ∀ ε : Fin n → Bool, (∑ i, sgn (ε i)) ^ 2 = ∑ i, ∑ j, sgn (ε i) * sgn (ε j) := by
    intro ε; rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have : ∀ i : Fin n, ∑ ε : Fin n → Bool, ∑ j, sgn (ε i) * sgn (ε j) = 2 ^ n := by
    intro i
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp_rw [← sq, sgn_sq]; simp
    · intro j _ hji; exact sum_sgn_mul_sgn (Ne.symm hji)
    · simp
  simp_rw [this]
  simp [mul_comm]

theorem sum_abs_sum_sgn_le (n : ℕ) :
    ∑ ε : Fin n → Bool, |∑ i, sgn (ε i)| ≤ 2 ^ n * Real.sqrt n := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n → Bool)))
    (f := fun ε => |∑ i, sgn (ε i)|)
  simp only [sq_abs, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    sum_sq_sum_sgn] at hcs
  have h0 : 0 ≤ ∑ ε : Fin n → Bool, |∑ i, sgn (ε i)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hr : (2 : ℝ) ^ n * Real.sqrt n = Real.sqrt (((2 : ℝ) ^ n) ^ 2 * n) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hr]
  apply Real.le_sqrt_of_sq_le
  calc (∑ ε : Fin n → Bool, |∑ i, sgn (ε i)|) ^ 2 ≤ (2 ^ n : ℕ) * (2 ^ n * n) := hcs
    _ = ((2 : ℝ) ^ n) ^ 2 * n := by push_cast; ring

/-! ### The pointwise contraction bound -/

/-- For a finite family `(R k, b k)` (`k : Fin N`) with `R k ⪰ 0`, `Tr (R k) ≤ τ`, `|b k| ≤ 1`,
and any sample `G`, writing `Y k i = b k − ⟨W(Gᵢ), R k⟩` and adjoining the zero function:
`∑_ε sup_τ (1/n) ∑ᵢ εᵢ |Y τ i| ≤ (1/n) ∑_ε (|∑ᵢ εᵢ| + τ r_ε / √d)`, where `r_ε` is any
`QFBound` of `∑ᵢ εᵢ (Gᵢ Gᵢᵀ − I)`. -/
theorem contraction_abs_linear {n N : ℕ} (G : Fin n → Fin d → ℝ) (R : Fin N → SqMat d)
    (b : Fin N → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (hR : ∀ k, (R k).PosSemidef) (hRt : ∀ k, (R k).trace ≤ τ)
    (hb : ∀ k, |b k| ≤ 1) (r : (Fin n → Bool) → ℝ) (hr0 : ∀ ε, 0 ≤ r ε)
    (hr : ∀ ε, QFBound (∑ i, sgn (ε i) • (vecMulVec (G i) (G i) - 1)) (r ε)) :
    ∑ ε : Fin n → Bool, (⨆ κ : Option (Fin N),
      (0 + ∑ i, sgn (ε i) * (fun x : ℝ => |x| / n) (Option.elim κ 0
        (fun k => b k - frobPair (quadFeature (G i)) (R k))))) ≤
      ∑ ε : Fin n → Bool, (1 / (n : ℝ)) * (|∑ i, sgn (ε i)| + τ * r ε / Real.sqrt d) := by
  set t : Option (Fin N) → Fin n → ℝ := fun κ i =>
    Option.elim κ 0 (fun k => b k - frobPair (quadFeature (G i)) (R k))
  obtain ⟨M, hM⟩ : ∃ M, ∀ κ i, |t κ i| ≤ M := by
    refine ⟨∑ κ : Option (Fin N), ∑ i, |t κ i|, fun κ i => ?_⟩
    calc |t κ i| ≤ ∑ i, |t κ i| := Finset.single_le_sum (f := fun i => |t κ i|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ _ := Finset.single_le_sum (f := fun κ => ∑ i, |t κ i|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ κ)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hφ : ∀ (i : Fin n) (u v : ℝ), |(fun x : ℝ => |x| / n) u - (fun x : ℝ => |x| / n) v|
      ≤ |u / n - v / n| := by
    intro i u v
    simp only
    rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_nonneg hn0]
    exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub u v) hn0
  -- apply contraction to `t / n` with `φ = |·|`
  have hcon := rademacher_contraction n (fun κ i => t κ i / n) (fun _ => 0)
    (fun _ => fun x : ℝ => |x|) (fun _ u v => abs_abs_sub_abs_le_abs_sub u v)
    (M := M / 1 + M) (Mc := 0) (fun κ i => by
      rcases (Nat.eq_zero_or_pos n) with h | h
      · subst h; exact i.elim0
      · have : |t κ i / n| ≤ |t κ i| := by
          rw [abs_div, abs_of_nonneg hn0]
          exact div_le_self (abs_nonneg _) (by exact_mod_cast h)
        have := hM κ i
        have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM κ i)
        linarith [abs_nonneg (t κ i / n)])
    (fun _ => by simp)
  have e1 : ∀ ε : Fin n → Bool, (⨆ κ : Option (Fin N),
      (0 + ∑ i, sgn (ε i) * (fun x : ℝ => |x| / n) (t κ i))) =
      ⨆ κ, ((fun _ => (0 : ℝ)) κ + ∑ i, sgn (ε i) * (fun _ => fun x : ℝ => |x|) i (t κ i / n)) := by
    intro ε
    congr 1; funext κ
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_div, abs_of_nonneg hn0]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun ε _ => e1 ε)) ?_
  refine hcon.trans (Finset.sum_le_sum fun ε _ => ?_)
  -- the linear sup
  have : Nonempty (Option (Fin N)) := ⟨none⟩
  refine ciSup_le fun κ => ?_
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  rcases κ with _ | k
  · simp only [Option.elim, t, zero_div, mul_zero, Finset.sum_const_zero, zero_add]
    have hr0' : 0 ≤ τ * r ε / Real.sqrt d := by have := hr0 ε; positivity
    have := abs_nonneg (∑ i, sgn (ε i))
    have : 0 ≤ (1 / (n : ℝ)) := by positivity
    positivity
  · simp only [zero_add, Option.elim, t]
    -- ∑ εᵢ (b − ⟨Wᵢ, R⟩)/n = (b ∑ εᵢ − ⟨∑ εᵢ Wᵢ, R⟩)/n
    have hW : ∀ i, frobPair (quadFeature (G i)) (R k) =
        (Real.sqrt d)⁻¹ * frobPair (vecMulVec (G i) (G i) - 1) (R k) := fun i =>
      frobPair_smul_left _ _ _
    have hlin : ∑ i, sgn (ε i) * ((b k - frobPair (quadFeature (G i)) (R k)) / n) =
        (1 / (n : ℝ)) * (b k * ∑ i, sgn (ε i) - (Real.sqrt d)⁻¹ *
          frobPair (∑ i, sgn (ε i) • (vecMulVec (G i) (G i) - 1)) (R k)) := by
      rw [frobPair_sum_left]
      simp only [frobPair_smul_left, hW, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hlin]
    have hdual := abs_frobPair_le_of_QFBound (hR k) (hr ε)
    have hb1 : b k * ∑ i, sgn (ε i) ≤ |∑ i, sgn (ε i)| := by
      calc b k * ∑ i, sgn (ε i) ≤ |b k * ∑ i, sgn (ε i)| := le_abs_self _
        _ = |b k| * |∑ i, sgn (ε i)| := abs_mul _ _
        _ ≤ 1 * |∑ i, sgn (ε i)| := mul_le_mul_of_nonneg_right (hb k) (abs_nonneg _)
        _ = _ := one_mul _
    have hr0 := hr0 ε
    have h2 : -((Real.sqrt d)⁻¹ * frobPair (∑ i, sgn (ε i) • (vecMulVec (G i) (G i) - 1)) (R k))
        ≤ τ * r ε / Real.sqrt d := by
      have h3 : -(frobPair (∑ i, sgn (ε i) • (vecMulVec (G i) (G i) - 1)) (R k)) ≤ τ * r ε := by
        have := (abs_le.mp hdual).1
        nlinarith [hRt k]
      rw [div_eq_mul_inv, mul_comm (τ * r ε)]
      have := inv_nonneg.mpr hsd
      nlinarith
    have hn' : 0 ≤ 1 / (n : ℝ) := by positivity
    calc (1 / (n : ℝ)) * (b k * ∑ i, sgn (ε i) - (Real.sqrt d)⁻¹ *
          frobPair (∑ i, sgn (ε i) • (vecMulVec (G i) (G i) - 1)) (R k))
        ≤ (1 / (n : ℝ)) * (|∑ i, sgn (ε i)| + τ * r ε / Real.sqrt d) := by
          apply mul_le_mul_of_nonneg_left _ hn'
          linarith
      _ = _ := rfl

end EllipsoidFitting.TighterWindow
