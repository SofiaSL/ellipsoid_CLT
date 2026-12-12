import Mathlib
import tighter.exact_covering_sudakov
import tighter.exact_lighttail_block

/-!
# Rectangular operator norm: gauge properties and Gaussian median bound (worker A13)

`opN X = sup_{|u|,|w| ≤ 1} uᵀ X w` for `X : p × q`. Proved here:

* `opN_isCovGauge`: subadditive, even, positively homogeneous, continuous;
* `msq_le_of_rectNucLe`: `‖X‖_F² ≤ s · ‖X‖_op` when `‖X‖_* ≤ s` (dual form `RectNucLe`);
* `colSq_le_opN_sq`: every column norm is at most `‖X‖_op`;
* `opN_median`: `μ{‖G‖_op ≤ Mop p q} ≥ 1/2` for a standard Gaussian `p × q` matrix, with
  `Mop p q = 2 √(2((p+q) log 9 + log 2))` (1/4-nets and a union bound).
-/

namespace EllipsoidFitting.TighterWindow

open MeasureTheory Real Finset Matrix
open scoped ENNReal

variable {p q : ℕ}

/-- The bilinear form `uᵀ X w`. -/
noncomputable def cbil (X : Fin p → Fin q → ℝ) (u : Fin p → ℝ) (w : Fin q → ℝ) : ℝ :=
  ∑ a, ∑ j, u a * X a j * w j

/-- Pairs of vectors in the unit balls. -/
def unitPairs (p q : ℕ) : Set ((Fin p → ℝ) × (Fin q → ℝ)) :=
  {uw | sqSum uw.1 ≤ 1 ∧ sqSum uw.2 ≤ 1}

/-- The rectangular operator norm. -/
noncomputable def opN (X : Fin p → Fin q → ℝ) : ℝ := ⨆ uw : unitPairs p q, cbil X uw.1.1 uw.1.2

/-- Rank-one matrix `u wᵀ`. -/
def rk1 (u : Fin p → ℝ) (w : Fin q → ℝ) : Fin p → Fin q → ℝ := fun a j => u a * w j

theorem cbil_eq_mdot (X : Fin p → Fin q → ℝ) (u : Fin p → ℝ) (w : Fin q → ℝ) :
    cbil X u w = mdot (rk1 u w) X := by
  simp only [cbil, mdot, rk1]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

theorem msq_rk1 (u : Fin p → ℝ) (w : Fin q → ℝ) : msq (rk1 u w) = sqSum u * sqSum w := by
  simp only [msq, rk1, sqSum, mul_pow, Finset.sum_mul_sum]

theorem mdot_sq_le (x y : Fin p → Fin q → ℝ) : mdot x y ^ 2 ≤ msq x * msq y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p × Fin q))
    (fun ij => x ij.1 ij.2) (fun ij => y ij.1 ij.2)
  simp only [mdot, msq]
  rw [← Finset.univ_product_univ] at h
  simp only [Finset.sum_product] at h
  exact h

theorem abs_le_one_of_sqSum {n : ℕ} {u : Fin n → ℝ} (hu : sqSum u ≤ 1) (i : Fin n) : |u i| ≤ 1 := by
  have : u i ^ 2 ≤ sqSum u := by
    unfold sqSum
    exact Finset.single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← sq_le_one_iff_abs_le_one]; linarith

theorem cbil_le_l1 (X : Fin p → Fin q → ℝ) {u : Fin p → ℝ} {w : Fin q → ℝ} (hu : sqSum u ≤ 1)
    (hw : sqSum w ≤ 1) : cbil X u w ≤ ∑ a, ∑ j, |X a j| := by
  unfold cbil
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => ?_
  calc u a * X a j * w j ≤ |u a * X a j * w j| := le_abs_self _
    _ = |u a| * |X a j| * |w j| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |X a j| * 1 := by
        gcongr
        · exact abs_le_one_of_sqSum hu a
        · exact abs_le_one_of_sqSum hw j
    _ = |X a j| := by ring

instance unitPairs_nonempty : Nonempty (unitPairs p q) :=
  ⟨⟨(0, 0), by simp [unitPairs, sqSum]⟩⟩

theorem opN_bdd (X : Fin p → Fin q → ℝ) :
    BddAbove (Set.range fun uw : unitPairs p q => cbil X uw.1.1 uw.1.2) := by
  refine ⟨∑ a, ∑ j, |X a j|, ?_⟩
  rintro _ ⟨uw, rfl⟩
  exact cbil_le_l1 X uw.2.1 uw.2.2

theorem le_opN (X : Fin p → Fin q → ℝ) {u : Fin p → ℝ} {w : Fin q → ℝ} (hu : sqSum u ≤ 1)
    (hw : sqSum w ≤ 1) : cbil X u w ≤ opN X :=
  le_ciSup (f := fun uw : unitPairs p q => cbil X uw.1.1 uw.1.2) (opN_bdd X) ⟨(u, w), hu, hw⟩

theorem opN_le (X : Fin p → Fin q → ℝ) {c : ℝ}
    (h : ∀ u w, sqSum u ≤ 1 → sqSum w ≤ 1 → cbil X u w ≤ c) : opN X ≤ c :=
  ciSup_le fun uw => h _ _ uw.2.1 uw.2.2

theorem opN_nonneg (X : Fin p → Fin q → ℝ) : 0 ≤ opN X := by
  have := le_opN X (u := 0) (w := 0) (by simp [sqSum]) (by simp [sqSum])
  simpa [cbil] using this

theorem opN_le_l1 (X : Fin p → Fin q → ℝ) : opN X ≤ ∑ a, ∑ j, |X a j| :=
  opN_le X fun _ _ hu hw => cbil_le_l1 X hu hw

theorem cbil_add (X Y : Fin p → Fin q → ℝ) (u : Fin p → ℝ) (w : Fin q → ℝ) :
    cbil (X + Y) u w = cbil X u w + cbil Y u w := by
  simp only [cbil, ← Finset.sum_add_distrib, Pi.add_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

theorem cbil_smul (c : ℝ) (X : Fin p → Fin q → ℝ) (u : Fin p → ℝ) (w : Fin q → ℝ) :
    cbil (c • X) u w = c * cbil X u w := by
  simp only [cbil, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

theorem cbil_neg (X : Fin p → Fin q → ℝ) (u : Fin p → ℝ) (w : Fin q → ℝ) :
    cbil (-X) u w = cbil X (-u) w := by
  simp only [cbil, Pi.neg_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

theorem cbil_smul_left (X : Fin p → Fin q → ℝ) (c : ℝ) (u : Fin p → ℝ) (w : Fin q → ℝ) :
    cbil X (c • u) w = c * cbil X u w := by
  simp only [cbil, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

theorem cbil_smul_right (X : Fin p → Fin q → ℝ) (c : ℝ) (u : Fin p → ℝ) (w : Fin q → ℝ) :
    cbil X u (c • w) = c * cbil X u w := by
  simp only [cbil, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

theorem cbil_sub_left (X : Fin p → Fin q → ℝ) (u u' : Fin p → ℝ) (w : Fin q → ℝ) :
    cbil X (u - u') w = cbil X u w - cbil X u' w := by
  simp only [cbil, ← Finset.sum_sub_distrib, Pi.sub_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

theorem cbil_sub_right (X : Fin p → Fin q → ℝ) (u : Fin p → ℝ) (w w' : Fin q → ℝ) :
    cbil X u (w - w') = cbil X u w - cbil X u w' := by
  simp only [cbil, ← Finset.sum_sub_distrib, Pi.sub_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

theorem opN_add (X Y : Fin p → Fin q → ℝ) : opN (X + Y) ≤ opN X + opN Y :=
  opN_le _ fun u w hu hw => by
    rw [cbil_add]; exact add_le_add (le_opN X hu hw) (le_opN Y hu hw)

theorem opN_neg (X : Fin p → Fin q → ℝ) : opN (-X) = opN X := by
  have h1 : ∀ Y : Fin p → Fin q → ℝ, opN (-Y) ≤ opN Y := fun Y =>
    opN_le _ fun u w hu hw => by
      rw [cbil_neg]
      have : sqSum (-u) ≤ 1 := by simpa [sqSum] using hu
      exact le_opN Y this hw
  exact le_antisymm (h1 X) (by simpa using h1 (-X))

theorem opN_smul_le {c : ℝ} (hc : 0 ≤ c) (X : Fin p → Fin q → ℝ) : opN (c • X) ≤ c * opN X :=
  opN_le _ fun u w hu hw => by
    rw [cbil_smul]; exact mul_le_mul_of_nonneg_left (le_opN X hu hw) hc

theorem opN_smul {c : ℝ} (hc : 0 ≤ c) (X : Fin p → Fin q → ℝ) : opN (c • X) = c * opN X := by
  rcases hc.eq_or_lt with rfl | hc'
  · have h0 : opN (0 : Fin p → Fin q → ℝ) ≤ 0 := opN_le _ fun u w _ _ => by simp [cbil]
    simp only [zero_smul, zero_mul]
    exact le_antisymm h0 (opN_nonneg _)
  · refine le_antisymm (opN_smul_le hc X) ?_
    have := opN_smul_le (inv_nonneg.mpr hc) (c • X)
    rw [smul_smul, inv_mul_cancel₀ hc'.ne', one_smul] at this
    calc c * opN X ≤ c * (c⁻¹ * opN (c • X)) := by gcongr
      _ = opN (c • X) := by field_simp

theorem opN_continuous : Continuous (opN : (Fin p → Fin q → ℝ) → ℝ) := by
  have hL : ∀ X Y : Fin p → Fin q → ℝ, dist (opN X) (opN Y) ≤ (p * q : ℝ) * dist X Y := by
    intro X Y
    have h1 : opN X ≤ opN Y + opN (X - Y) := by
      have := opN_add Y (X - Y); simpa using this
    have h2 : opN Y ≤ opN X + opN (X - Y) := by
      have := opN_add X (Y - X); rw [← opN_neg (Y - X), neg_sub] at this; simpa using this
    have h3 : opN (X - Y) ≤ (p * q : ℝ) * dist X Y := by
      refine (opN_le_l1 _).trans ?_
      calc ∑ a, ∑ j, |(X - Y) a j| ≤ ∑ _a : Fin p, ∑ _j : Fin q, dist X Y := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => ?_
            have := (dist_le_pi_dist (X a) (Y a) j).trans (dist_le_pi_dist X Y a)
            rw [Real.dist_eq] at this
            simpa using this
        _ = (p * q : ℝ) * dist X Y := by simp; ring
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith
  refine (LipschitzWith.of_dist_le_mul (K := (p : NNReal) * q) fun X Y => ?_).continuous
  simpa [NNReal.coe_mul] using hL X Y

theorem opN_isCovGauge : IsCovGauge (opN : (Fin p → Fin q → ℝ) → ℝ) :=
  ⟨opN_add, opN_neg, fun _ hc X => opN_smul hc X, opN_continuous⟩

theorem sqSum_eq_dot {n : ℕ} (x : Fin n → ℝ) : sqSum x = x ⬝ᵥ x := by
  simp [sqSum, dotProduct, sq]

theorem l2_sq {n : ℕ} (x : Fin n → ℝ) : l2 x ^ 2 = sqSum x := Real.sq_sqrt (sqSum_nonneg x)

/-- `uᵀ X w ≤ |u| |w| ‖X‖_op`. -/
theorem cbil_le_l2 (X : Fin p → Fin q → ℝ) (u : Fin p → ℝ) (w : Fin q → ℝ) :
    cbil X u w ≤ l2 u * l2 w * opN X := by
  have hu0 := l2_nonneg u
  have hw0 := l2_nonneg w
  rcases hu0.eq_or_lt with hu | hu
  · have : sqSum u = 0 := by rw [← l2_sq, ← hu]; ring
    have hu' : u = 0 := by
      funext i
      have h := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i)) |>.mp this i
        (Finset.mem_univ i)
      simpa using h
    subst hu'; simp [cbil, ← hu]
  rcases hw0.eq_or_lt with hw | hw
  · have : sqSum w = 0 := by rw [← l2_sq, ← hw]; ring
    have hw' : w = 0 := by
      funext i
      have h := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i)) |>.mp this i
        (Finset.mem_univ i)
      simpa using h
    subst hw'; simp [cbil, ← hw]
  have hu1 : sqSum ((l2 u)⁻¹ • u) ≤ 1 := by
    rw [sqSum_smul, ← l2_sq, inv_pow, inv_mul_cancel₀ (by positivity)]
  have hw1 : sqSum ((l2 w)⁻¹ • w) ≤ 1 := by
    rw [sqSum_smul, ← l2_sq, inv_pow, inv_mul_cancel₀ (by positivity)]
  have h := le_opN X hu1 hw1
  rw [cbil_smul_left, cbil_smul_right] at h
  have e : cbil X u w = l2 u * l2 w * ((l2 u)⁻¹ * ((l2 w)⁻¹ * cbil X u w)) := by
    field_simp
  rw [e]
  gcongr

theorem dot_le_of_cbil {n : ℕ} {v : Fin n → ℝ} {s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c)
    (h : v ⬝ᵥ v ≤ c * l2 v * s) : v ⬝ᵥ v ≤ c ^ 2 * s ^ 2 := by
  have hv : v ⬝ᵥ v = l2 v ^ 2 := by rw [l2_sq, sqSum_eq_dot]
  rw [hv] at h ⊢
  have h0 := l2_nonneg v
  have : l2 v ≤ c * s := by
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · nlinarith
  nlinarith

/-- Every column norm is at most `‖X‖_op`. -/
theorem colSq_le_opN_sq (X : Fin p → Fin q → ℝ) (j : Fin q) :
    ltCol (Matrix.of X) j ⬝ᵥ ltCol (Matrix.of X) j ≤ opN X ^ 2 := by
  set v := ltCol (Matrix.of X) j
  have he : cbil X v (Pi.single j 1) = v ⬝ᵥ v := by
    simp [cbil, v, ltCol, dotProduct, Pi.single_apply]
  have hs : sqSum (Pi.single j (1 : ℝ)) = 1 := by
    simp [sqSum, Pi.single_apply]
  have hl : l2 (Pi.single j (1 : ℝ)) = 1 := by simp [l2, hs]
  have h := cbil_le_l2 X v (Pi.single j 1)
  rw [he, hl] at h
  have := dot_le_of_cbil (c := 1) (opN_nonneg X) zero_le_one (by linarith)
  simpa using this

theorem msq_eq_sum_col (X : Fin p → Fin q → ℝ) :
    msq X = ∑ j, ltCol (Matrix.of X) j ⬝ᵥ ltCol (Matrix.of X) j := by
  simp only [msq, ltCol, dotProduct, Matrix.of_apply, sq]
  exact Finset.sum_comm

/-- `‖X‖_F² ≤ ‖X‖_* ‖X‖_op`. -/
theorem msq_le_of_rectNucLe {X : Fin p → Fin q → ℝ} {s : ℝ} (hX : RectNucLe (Matrix.of X) s) :
    msq X ≤ s * opN X := by
  set s0 := opN X
  have hs0 := opN_nonneg X
  rcases hs0.eq_or_lt with h0 | hpos
  · have : msq X ≤ 0 := by
      rw [msq_eq_sum_col]
      refine Finset.sum_nonpos fun j _ => ?_
      have := colSq_le_opN_sq X j
      rw [← h0] at this; simpa using this
    have hz : s * s0 = 0 := by simp [s0, ← h0]
    linarith
  set Δ : Matrix (Fin q) (Fin p) ℝ := s0⁻¹ • (Matrix.of X)ᵀ
  have hΔ : RectOpLe Δ := by
    intro x
    set v := (Matrix.of X)ᵀ *ᵥ x
    have he : cbil X x v = v ⬝ᵥ v := by
      calc cbil X x v = ∑ j, ∑ a, x a * X a j * v j := Finset.sum_comm
        _ = ∑ j, v j * v j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          simp only [v, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
          exact Finset.sum_congr rfl fun a _ => mul_comm _ _
        _ = v ⬝ᵥ v := rfl
    have h := cbil_le_l2 X x v
    rw [he] at h
    have h2 := dot_le_of_cbil hpos.le (l2_nonneg x) (by linarith)
    rw [l2_sq, sqSum_eq_dot] at h2
    have eΔ : Δ *ᵥ x = s0⁻¹ • v := Matrix.smul_mulVec _ _ _
    rw [eΔ, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have : s0⁻¹ * (s0⁻¹ * (v ⬝ᵥ v)) = (v ⬝ᵥ v) / s0 ^ 2 := by field_simp
    rw [this, div_le_iff₀ (by positivity)]
    linarith
  have ht := hX Δ hΔ
  have e : (Δ * Matrix.of X).trace = s0⁻¹ * msq X := by
    simp only [Δ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, msq, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e] at ht
  have := (inv_mul_le_iff₀ hpos).mp ht
  linarith

/-- The Gaussian median scale. -/
noncomputable def Mop (p q : ℕ) : ℝ := 2 * Real.sqrt (2 * ((p + q) * Real.log 9 + Real.log 2))

theorem Mop_pos (p q : ℕ) : 0 < Mop p q := by
  unfold Mop
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have : 0 ≤ ((p : ℝ) + q) * Real.log 9 := by positivity
  positivity

theorem Mop_sq (p q : ℕ) : Mop p q ^ 2 = 8 * ((p + q) * Real.log 9 + Real.log 2) := by
  unfold Mop
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have : 0 ≤ ((p : ℝ) + q) * Real.log 9 := by positivity
  rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

/-- **Gaussian median bound for the rectangular operator norm.** -/
theorem opN_median (p q : ℕ) : (1 / 2 : ℝ≥0∞) ≤ matGauss p q {y | opN y ≤ Mop p q} := by
  classical
  obtain ⟨Nu, hNuS, hNuc, hNu⟩ := exists_l2_net {u : Fin p → ℝ | sqSum u ≤ 1} (fun x hx => hx)
    (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨Nw, hNwS, hNwc, hNw⟩ := exists_l2_net {w : Fin q → ℝ | sqSum w ≤ 1} (fun x hx => hx)
    (show (0 : ℝ) < 1 / 4 by norm_num)
  set t := Real.sqrt (2 * ((p + q) * Real.log 9 + Real.log 2))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hpq : 0 ≤ ((p : ℝ) + q) * Real.log 9 := by positivity
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 2 * ((p + q) * Real.log 9 + Real.log 2) := Real.sq_sqrt (by positivity)
  have hM : Mop p q = 2 * t := rfl
  set S := {y : Fin p → Fin q → ℝ | opN y ≤ Mop p q}
  have hS : MeasurableSet S := (isClosed_le opN_continuous continuous_const).measurableSet
  have hsub : Sᶜ ⊆ ⋃ u ∈ Nu, ⋃ w ∈ Nw, {y | t ≤ mdot (rk1 u w) y} := by
    intro y hy
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_le] at hcon
    apply hy
    change opN y ≤ Mop p q
    have hb : opN y ≤ t + opN y / 2 := opN_le y fun u w hu hw => by
      obtain ⟨u0, hu0, hu0d⟩ := hNu u hu
      obtain ⟨w0, hw0, hw0d⟩ := hNw w hw
      have hu0b : sqSum u0 ≤ 1 := hNuS hu0
      have hl2u0 : l2 u0 ≤ 1 := by
        unfold l2; rw [Real.sqrt_le_one]; exact hu0b
      have hl2w : l2 w ≤ 1 := by
        unfold l2; rw [Real.sqrt_le_one]; exact hw
      have e : cbil y u w = cbil y u0 w0 + cbil y (u - u0) w + cbil y u0 (w - w0) := by
        rw [cbil_sub_left, cbil_sub_right]; ring
      have h1 : cbil y u0 w0 < t := by rw [cbil_eq_mdot]; exact hcon u0 hu0 w0 hw0
      have h2 := cbil_le_l2 y (u - u0) w
      have h3 := cbil_le_l2 y u0 (w - w0)
      have hs := opN_nonneg y
      have h4 : l2 (u - u0) * l2 w * opN y ≤ 1 / 4 * 1 * opN y :=
        mul_le_mul_of_nonneg_right (mul_le_mul hu0d hl2w (l2_nonneg _) (by norm_num)) hs
      have h5 : l2 u0 * l2 (w - w0) * opN y ≤ 1 * (1 / 4) * opN y :=
        mul_le_mul_of_nonneg_right (mul_le_mul hl2u0 hw0d (l2_nonneg _) zero_le_one) hs
      linarith
    rw [hM]; linarith
  have hθ : ∀ u ∈ Nu, ∀ w ∈ Nw, msq (rk1 u w) ≤ 1 := fun u hu w hw => by
    rw [msq_rk1]
    have h1 : sqSum u ≤ 1 := hNuS hu
    have h2 : sqSum w ≤ 1 := hNwS hw
    nlinarith [sqSum_nonneg u, sqSum_nonneg w]
  have hcompl : matGauss p q Sᶜ ≤ 1 / 2 := by
    calc matGauss p q Sᶜ ≤ matGauss p q (⋃ u ∈ Nu, ⋃ w ∈ Nw, {y | t ≤ mdot (rk1 u w) y}) :=
          measure_mono hsub
      _ ≤ ∑ u ∈ Nu, matGauss p q (⋃ w ∈ Nw, {y | t ≤ mdot (rk1 u w) y}) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ u ∈ Nu, ∑ w ∈ Nw, matGauss p q {y | t ≤ mdot (rk1 u w) y} :=
          Finset.sum_le_sum fun u _ => measure_biUnion_finset_le _ _
      _ ≤ ∑ _u ∈ Nu, ∑ _w ∈ Nw, ENNReal.ofReal (exp (-(t ^ 2) / 2)) :=
          Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw =>
            matGauss_tail _ (hθ u hu w hw) ht0
      _ = ENNReal.ofReal (Nu.card * (Nw.card * exp (-(t ^ 2) / 2))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hc1 : (Nu.card : ℝ) ≤ 9 ^ p := by
            have := hNuc; norm_num at this; exact this
          have hc2 : (Nw.card : ℝ) ≤ 9 ^ q := by
            have := hNwc; norm_num at this; exact this
          have he : (9 : ℝ) ^ p * (9 ^ q * exp (-(t ^ 2) / 2)) = 1 / 2 := by
            rw [ht2]
            have : -(2 * ((p + q) * Real.log 9 + Real.log 2)) / 2 =
                -((p : ℝ) * Real.log 9) + (-((q : ℝ) * Real.log 9) + -Real.log 2) := by ring
            rw [this, exp_add, exp_add, Real.exp_neg, Real.exp_neg, Real.exp_neg, Real.exp_nat_mul,
              Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
            field_simp
          rw [← he]
          have := exp_pos (-(t ^ 2) / 2)
          exact mul_le_mul hc1 (mul_le_mul_of_nonneg_right hc2 this.le) (by positivity)
            (by positivity)
      _ = 1 / 2 := by simp
  have htot := measure_add_measure_compl (μ := matGauss p q) hS
  rw [measure_univ] at htot
  have h12 : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := ENNReal.add_halves 1
  have : (1 / 2 : ℝ≥0∞) + 1 / 2 ≤ matGauss p q S + 1 / 2 := by
    calc (1 / 2 : ℝ≥0∞) + 1 / 2 = matGauss p q S + matGauss p q Sᶜ := by rw [h12, htot]
      _ ≤ matGauss p q S + 1 / 2 := by gcongr
  exact (ENNReal.add_le_add_iff_right (by simp)).mp this

end EllipsoidFitting.TighterWindow
