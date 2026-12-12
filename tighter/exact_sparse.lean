import Mathlib
import tighter.lower_exactifier

/-!
# KS Proposition 3.3 (48): the sparse nuclear-norm lower bound from the a priori event (44)

KS (arXiv:2608.27372, Proposition 3.3) derive (48) deterministically on the event (44) of
Proposition 3.1:

* (44a) `‖Q_I - I‖_op ≤ ε` for `|I| ≤ s`, `Q_I = (⟨Wᵢ, Wⱼ⟩/d)_{i,j ∈ I}`, `ε = C (log d)^{3/2}/√d`;
* (44b) `‖X_I‖_op² ≤ B` for `|I| ≤ s`, `B = C² d log d`.

This file formalizes that deterministic argument (with the certificate
`A = (1/d) ∑_{i∈I} yᵢ Wᵢ`, `Q_I y = sgn λ`), in the general form

`sparse_nucGe`: on (44a)/(44b) with `ε ≤ 1/2`, every `λ` supported on `I` satisfies
`‖L*_X λ‖_* ≥ ‖λ‖₁ / r`, `r = d^{-3/2} ((1 + 2ε√|I|) B + 2|I|)`,

and the probability wrapper `ksSparseHyp_of_ks44`: `KSSparseHyp m` follows from the named
hypothesis `KS44Hyp m` (the probabilistic content of KS (44): ALPTJ's restricted isometry for
`Q_I` plus the operator-norm bound for `X_I`), for every sample-size sequence `m`.
-/

open MeasureTheory Filter Topology Matrix Finset
open scoped ENNReal

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d m : ℕ}

/-! ### Linear algebra helpers -/

theorem frobInner_sum_smul_left (s : Finset (Fin m)) (c : Fin m → ℝ) (A : Fin m → Mat d)
    (B : Mat d) : frobInner (∑ i ∈ s, c i • A i) B = ∑ i ∈ s, c i * frobInner (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner_zero_left]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, frobInner_add_left, frobInner_smul_left, ih]

theorem frobInner_adjMap_left (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) (B : Mat d) :
    frobInner (adjMap v x) B = ∑ i, x i * frobInner (features v i) B := by
  unfold adjMap
  exact frobInner_sum_smul_left univ x (features v) B

theorem feature_isSymm (g : Fin d → ℝ) : (feature d g).IsSymm := by
  unfold feature IsSymm
  rw [transpose_smul, transpose_sub, transpose_one]
  congr 2
  ext i j; simp [vecMulVec_apply, mul_comm]

theorem quadForm_feature (g z : Fin d → ℝ) :
    z ⬝ᵥ (feature d g *ᵥ z) = (Real.sqrt d)⁻¹ * ((g ⬝ᵥ z) ^ 2 - z ⬝ᵥ z) := by
  unfold feature
  rw [smul_mulVec, dotProduct_smul, sub_mulVec, one_mulVec, dotProduct_sub, smul_eq_mul]
  congr 2
  simp only [dotProduct, mulVec, vecMulVec_apply, sq, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

theorem sum_sq_le_of_supported {I : Finset (Fin m)} {y : Fin m → ℝ} (hy : ∀ i, i ∉ I → y i = 0) :
    ∑ i ∈ I, y i ^ 2 = sqSum y := by
  unfold sqSum
  rw [← sum_subset (subset_univ I)]
  intro i _ hi; simp [hy i hi]

/-! ### The Gram operator on a support -/

/-- `G(y)ⱼ = (1/d) ∑ᵢ ⟨Wᵢ, Wⱼ⟩ yᵢ`. -/
noncomputable def gramApply (v : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (j : Fin m) : ℝ :=
  (1 / d) * ∑ i, frobInner (features v i) (features v j) * y i

/-- KS (44a) on `I`, squared: `∑_{j∈I} (G y - y)ⱼ² ≤ ε² ‖y‖²` for `y` supported on `I`. -/
def GramRIP (v : Fin m → Fin d → ℝ) (I : Finset (Fin m)) (ε : ℝ) : Prop :=
  ∀ y : Fin m → ℝ, (∀ i, i ∉ I → y i = 0) →
    ∑ j ∈ I, (gramApply v y j - y j) ^ 2 ≤ ε ^ 2 * sqSum y

/-- KS (44b) on `I`: `∑_{i∈I} (xᵢ · z)² ≤ B ‖z‖²`. -/
def ColBound (v : Fin m → Fin d → ℝ) (I : Finset (Fin m)) (B : ℝ) : Prop :=
  ∀ z : Fin d → ℝ, ∑ i ∈ I, (v i ⬝ᵥ z) ^ 2 ≤ B * (z ⬝ᵥ z)

theorem gramApply_add (v : Fin m → Fin d → ℝ) (y y' : Fin m → ℝ) (j : Fin m) :
    gramApply v (y + y') j = gramApply v y j + gramApply v y' j := by
  simp only [gramApply, Pi.add_apply, mul_add, sum_add_distrib]

theorem gramApply_smul (v : Fin m → Fin d → ℝ) (c : ℝ) (y : Fin m → ℝ) (j : Fin m) :
    gramApply v (c • y) j = c * gramApply v y j := by
  simp only [gramApply, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl; intro i _; ring

theorem abs_sum_le_sqrt {I : Finset (Fin m)} (a b : Fin m → ℝ) :
    (∑ j ∈ I, a j * b j) ^ 2 ≤ (∑ j ∈ I, a j ^ 2) * ∑ j ∈ I, b j ^ 2 :=
  sum_mul_sq_le_sq_mul_sq I a b

/-- Coercivity: `∑_{j∈I} yⱼ (G y)ⱼ ≥ (1 - ε) ‖y‖²`. -/
theorem gram_coercive {v : Fin m → Fin d → ℝ} {I : Finset (Fin m)} {ε : ℝ} (hε : 0 ≤ ε)
    (hQ : GramRIP v I ε) {y : Fin m → ℝ} (hy : ∀ i, i ∉ I → y i = 0) :
    (1 - ε) * sqSum y ≤ ∑ j ∈ I, y j * gramApply v y j := by
  have hS := sum_sq_le_of_supported hy
  have hcs := abs_sum_le_sqrt (I := I) y (fun j => gramApply v y j - y j)
  have hq := hQ y hy
  rw [hS] at hcs
  have hS0 : 0 ≤ sqSum y := sqSum_nonneg y
  set P := ∑ j ∈ I, y j * (gramApply v y j - y j)
  have hP : P ^ 2 ≤ (ε * sqSum y) ^ 2 := by
    calc P ^ 2 ≤ sqSum y * ∑ j ∈ I, (gramApply v y j - y j) ^ 2 := hcs
      _ ≤ sqSum y * (ε ^ 2 * sqSum y) := mul_le_mul_of_nonneg_left hq hS0
      _ = (ε * sqSum y) ^ 2 := by ring
  have hP' : -(ε * sqSum y) ≤ P := (abs_le_of_sq_le_sq' hP (mul_nonneg hε hS0)).1
  have e : ∑ j ∈ I, y j * gramApply v y j = P + sqSum y := by
    simp only [P, ← hS, mul_sub, sum_sub_distrib, sq]; ring
  rw [e]; nlinarith

/-- Extension by zero from `I`. -/
noncomputable def extI (I : Finset (Fin m)) (u : I → ℝ) : Fin m → ℝ :=
  fun i => if h : i ∈ I then u ⟨i, h⟩ else 0

theorem extI_supported (I : Finset (Fin m)) (u : I → ℝ) : ∀ i, i ∉ I → extI I u i = 0 :=
  fun i hi => by simp [extI, hi]

/-- `Q_I` as a linear endomorphism of `ℝ^I`. -/
noncomputable def gramLin (v : Fin m → Fin d → ℝ) (I : Finset (Fin m)) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun u j := gramApply v (extI I u) j
  map_add' u u' := by
    funext j
    have : extI I (u + u') = extI I u + extI I u' := by
      funext i; by_cases h : i ∈ I <;> simp [extI, h]
    simp [this, gramApply_add]
  map_smul' c u := by
    funext j
    have : extI I (c • u) = c • extI I u := by
      funext i; by_cases h : i ∈ I <;> simp [extI, h]
    simp [this, gramApply_smul]

/-- Solvability of `Q_I y = e` on `I` (KS: `y = Q_I⁻¹ ε`). -/
theorem exists_gram_solution {v : Fin m → Fin d → ℝ} {I : Finset (Fin m)} {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε < 1) (hQ : GramRIP v I ε) (e : Fin m → ℝ) :
    ∃ y : Fin m → ℝ, (∀ i, i ∉ I → y i = 0) ∧ ∀ j ∈ I, gramApply v y j = e j := by
  have hinj : Function.Injective (gramLin v I) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hsup := extI_supported I u
    have hco := gram_coercive hε hQ hsup
    have hz : ∑ j ∈ I, extI I u j * gramApply v (extI I u) j = 0 := by
      apply sum_eq_zero; intro j hj
      have := congrFun hu ⟨j, hj⟩
      simp only [gramLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      rw [this, mul_zero]
    rw [hz] at hco
    have hS : sqSum (extI I u) = 0 := by
      have := sqSum_nonneg (extI I u)
      nlinarith
    funext j
    have h1 : extI I u j = 0 := by
      have hle : (extI I u j) ^ 2 ≤ sqSum (extI I u) :=
        single_le_sum (f := fun i => extI I u i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
      nlinarith [sq_nonneg (extI I u j)]
    simpa [extI, j.2] using h1
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨u, hu⟩ := hsurj (fun j => e j)
  refine ⟨extI I u, extI_supported I u, fun j hj => ?_⟩
  have := congrFun hu ⟨j, hj⟩
  simpa [gramLin] using this

/-- `‖y‖² ≤ 4 ∑_{j∈I} eⱼ²` when `ε ≤ 1/2`. -/
theorem gram_solution_l2 {v : Fin m → Fin d → ℝ} {I : Finset (Fin m)} {ε : ℝ} (hε : 0 ≤ ε)
    (hε2 : ε ≤ 1 / 2) (hQ : GramRIP v I ε) {y e : Fin m → ℝ} (hy : ∀ i, i ∉ I → y i = 0)
    (hye : ∀ j ∈ I, gramApply v y j = e j) : sqSum y ≤ 4 * ∑ j ∈ I, e j ^ 2 := by
  have hco := gram_coercive hε hQ hy
  have hsum : ∑ j ∈ I, y j * gramApply v y j = ∑ j ∈ I, y j * e j :=
    sum_congr rfl fun j hj => by rw [hye j hj]
  rw [hsum] at hco
  have hcs := abs_sum_le_sqrt (I := I) y e
  rw [sum_sq_le_of_supported hy] at hcs
  have hS0 := sqSum_nonneg y
  have hE0 : 0 ≤ ∑ j ∈ I, e j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (1 / 2) * sqSum y ≤ ∑ j ∈ I, y j * e j := by nlinarith
  have h2 : ((1 / 2) * sqSum y) ^ 2 ≤ sqSum y * ∑ j ∈ I, e j ^ 2 := by
    have : 0 ≤ (1 / 2) * sqSum y := by positivity
    nlinarith [pow_le_pow_left₀ this h1 2]
  rcases hS0.lt_or_eq with hpos | hzero
  · nlinarith
  · rw [← hzero]; positivity

/-- `|yᵢ| ≤ |eᵢ| + 2ε (∑_{j∈I} eⱼ²)^{1/2}` on `I`. -/
theorem gram_solution_linf {v : Fin m → Fin d → ℝ} {I : Finset (Fin m)} {ε : ℝ} (hε : 0 ≤ ε)
    (hε2 : ε ≤ 1 / 2) (hQ : GramRIP v I ε) {y e : Fin m → ℝ} (hy : ∀ i, i ∉ I → y i = 0)
    (hye : ∀ j ∈ I, gramApply v y j = e j) {i : Fin m} (hi : i ∈ I) :
    |y i| ≤ |e i| + 2 * ε * Real.sqrt (∑ j ∈ I, e j ^ 2) := by
  have hl2 := gram_solution_l2 hε hε2 hQ hy hye
  have hq := hQ y hy
  have hE0 : 0 ≤ ∑ j ∈ I, e j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hdi : (gramApply v y i - y i) ^ 2 ≤ (2 * ε * Real.sqrt (∑ j ∈ I, e j ^ 2)) ^ 2 := by
    have h1 : (gramApply v y i - y i) ^ 2 ≤ ∑ j ∈ I, (gramApply v y j - y j) ^ 2 :=
      single_le_sum (f := fun j => (gramApply v y j - y j) ^ 2) (fun _ _ => sq_nonneg _) hi
    rw [mul_pow, mul_pow, Real.sq_sqrt hE0]
    nlinarith [sq_nonneg ε]
  have habs : |gramApply v y i - y i| ≤ 2 * ε * Real.sqrt (∑ j ∈ I, e j ^ 2) :=
    abs_le_of_sq_le_sq' hdi (by positivity) |> fun h => abs_le.2 h
  rw [hye i hi] at habs
  calc |y i| = |e i - (e i - y i)| := by ring_nf
    _ ≤ |e i| + |e i - y i| := abs_sub _ _
    _ ≤ _ := by linarith

/-! ### The certificate and the deterministic Proposition 3.3 -/

theorem nucGe_of_certificate {M A : Mat d} {r s : ℝ} (hr : 0 < r) (hA : QFBound A r)
    (hMA : s ≤ frobInner M A) : NucGe M (s / r) := by
  intro s' hs'
  refine ⟨r⁻¹ • A, ⟨hA.1.smul _, fun x => ?_⟩, ?_⟩
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hr)]
    have := hA.2 x
    calc r⁻¹ * |x ⬝ᵥ (A *ᵥ x)| ≤ r⁻¹ * (r * (x ⬝ᵥ x)) :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.2 hr.le)
      _ = 1 * (x ⬝ᵥ x) := by field_simp
  · rw [frobInner_smul_right']
    have : s / r ≤ r⁻¹ * frobInner M A := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hMA (inv_nonneg.2 hr.le)
    linarith

theorem nucGe_mono {M : Mat d} {s s' : ℝ} (h : NucGe M s) (hs : s' ≤ s) : NucGe M s' :=
  fun t ht => h t (lt_of_lt_of_le ht hs)

/-- **KS Proposition 3.3, deterministic part.** On (44a) with `ε ≤ 1/2` and (44b) with bound
`B > 0`, every `λ` supported on `I` has `‖L*_X λ‖_* ≥ ‖λ‖₁ / r`,
`r = d^{-1} d^{-1/2} ((1 + 2ε√|I|) B + 2|I|)`. -/
theorem sparse_nucGe (hd : 0 < d) {v : Fin m → Fin d → ℝ} {I : Finset (Fin m)} {ε B : ℝ}
    (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (hB : 0 < B) (hQ : GramRIP v I ε) (hX : ColBound v I B)
    {x : Fin m → ℝ} (hx : ∀ i, i ∉ I → x i = 0) :
    NucGe (adjMap v x) (l1 x / ((1 / d) * (Real.sqrt d)⁻¹ *
      ((1 + 2 * ε * Real.sqrt I.card) * B + 2 * I.card))) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set e : Fin m → ℝ := fun j => if 0 ≤ x j then 1 else -1
  have he1 : ∀ j, |e j| = 1 := fun j => by simp only [e]; split_ifs <;> simp
  have hE : ∑ j ∈ I, e j ^ 2 = I.card := by
    have : ∀ j, e j ^ 2 = 1 := fun j => by rw [← sq_abs, he1]; norm_num
    simp [this]
  obtain ⟨y, hy, hye⟩ := exists_gram_solution hε (by linarith) hQ e
  have hl2 := gram_solution_l2 hε hε2 hQ hy hye
  rw [hE] at hl2
  have hlinf : ∀ i ∈ I, |y i| ≤ 1 + 2 * ε * Real.sqrt I.card := fun i hi => by
    have := gram_solution_linf hε hε2 hQ hy hye hi
    rwa [hE, he1] at this
  set Y := 1 + 2 * ε * Real.sqrt I.card
  set A : Mat d := (1 / (d : ℝ)) • ∑ i ∈ I, y i • features v i
  -- interpolation
  have hint : ∀ j, frobInner (features v j) A = gramApply v y j := by
    intro j
    simp only [A, frobInner_smul_right', gramApply]
    congr 1
    rw [frobInner_comm, frobInner_sum_smul_left, ← sum_subset (subset_univ I)]
    · apply sum_congr rfl; intro i _; rw [mul_comm]
    · intro i _ hi; simp [hy i hi]
  have hval : l1 x ≤ frobInner (adjMap v x) A := by
    rw [frobInner_adjMap_left]
    simp_rw [hint]
    rw [← sum_subset (subset_univ I) (fun i _ hi => by simp [hx i hi])]
    unfold l1
    rw [← sum_subset (subset_univ I) (fun i _ hi => by simp [hx i hi])]
    apply le_of_eq; apply sum_congr rfl; intro j hj
    rw [hye j hj]; simp only [e]; split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  -- the operator-norm bound
  have hsym : A.IsSymm := by
    unfold A IsSymm
    rw [transpose_smul, transpose_sum]
    congr 1
    apply sum_congr rfl; intro i _
    rw [transpose_smul, show features v i = feature d (v i) from rfl, (feature_isSymm _).eq]
  have hsumy : |∑ i ∈ I, y i| ≤ 2 * I.card := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := I) (f := y)
    rw [sum_sq_le_of_supported hy] at h1
    have h2 : (∑ i ∈ I, y i) ^ 2 ≤ (2 * (I.card : ℝ)) ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq' h2 (by positivity) |> fun h => abs_le.2 h
  have hY0 : 0 ≤ Y := by positivity
  have hqf : ∀ z : Fin d → ℝ, |z ⬝ᵥ (A *ᵥ z)| ≤
      (1 / d) * (Real.sqrt d)⁻¹ * (Y * B + 2 * I.card) * (z ⬝ᵥ z) := by
    intro z
    have hz0 : 0 ≤ z ⬝ᵥ z := by
      simp only [dotProduct]; exact sum_nonneg fun _ _ => mul_self_nonneg _
    have e1 : z ⬝ᵥ (A *ᵥ z) = (1 / d) * (Real.sqrt d)⁻¹ *
        (∑ i ∈ I, y i * (v i ⬝ᵥ z) ^ 2 - (∑ i ∈ I, y i) * (z ⬝ᵥ z)) := by
      calc z ⬝ᵥ (A *ᵥ z) = ∑ i ∈ I, (1 / (d : ℝ)) * (y i * (z ⬝ᵥ (features v i *ᵥ z))) := by
            simp only [A, smul_mulVec, sum_mulVec, dotProduct_smul, dotProduct_sum, smul_eq_mul]
            rw [mul_sum]
        _ = ∑ i ∈ I, (1 / (d : ℝ)) * (Real.sqrt d)⁻¹ * (y i * (v i ⬝ᵥ z) ^ 2 - y i * (z ⬝ᵥ z)) :=
            sum_congr rfl fun i _ => by
              rw [show features v i = feature d (v i) from rfl, quadForm_feature]; ring
        _ = _ := by rw [← mul_sum, sum_sub_distrib, ← sum_mul]
    rw [e1]
    have hc : 0 ≤ (1 / (d : ℝ)) * (Real.sqrt d)⁻¹ := by positivity
    suffices key : |∑ i ∈ I, y i * (v i ⬝ᵥ z) ^ 2 - (∑ i ∈ I, y i) * (z ⬝ᵥ z)| ≤
        (Y * B + 2 * I.card) * (z ⬝ᵥ z) by
      calc |(1 / (d : ℝ)) * (Real.sqrt d)⁻¹ *
            (∑ i ∈ I, y i * (v i ⬝ᵥ z) ^ 2 - (∑ i ∈ I, y i) * (z ⬝ᵥ z))|
          = (1 / (d : ℝ)) * (Real.sqrt d)⁻¹ *
            |∑ i ∈ I, y i * (v i ⬝ᵥ z) ^ 2 - (∑ i ∈ I, y i) * (z ⬝ᵥ z)| := by
            rw [abs_mul, abs_of_nonneg hc]
        _ ≤ (1 / (d : ℝ)) * (Real.sqrt d)⁻¹ * ((Y * B + 2 * I.card) * (z ⬝ᵥ z)) :=
            mul_le_mul_of_nonneg_left key hc
        _ = _ := by ring
    have hA1 : |∑ i ∈ I, y i * (v i ⬝ᵥ z) ^ 2| ≤ Y * B * (z ⬝ᵥ z) := by
      calc |∑ i ∈ I, y i * (v i ⬝ᵥ z) ^ 2| ≤ ∑ i ∈ I, |y i * (v i ⬝ᵥ z) ^ 2| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ I, Y * (v i ⬝ᵥ z) ^ 2 := sum_le_sum fun i hi => by
            rw [abs_mul, abs_of_nonneg (sq_nonneg (v i ⬝ᵥ z))]
            exact mul_le_mul_of_nonneg_right (hlinf i hi) (sq_nonneg _)
        _ = Y * ∑ i ∈ I, (v i ⬝ᵥ z) ^ 2 := by rw [mul_sum]
        _ ≤ Y * (B * (z ⬝ᵥ z)) := mul_le_mul_of_nonneg_left (hX z) hY0
        _ = Y * B * (z ⬝ᵥ z) := by ring
    have hA2 : |(∑ i ∈ I, y i) * (z ⬝ᵥ z)| ≤ 2 * I.card * (z ⬝ᵥ z) := by
      rw [abs_mul, abs_of_nonneg hz0]
      exact mul_le_mul_of_nonneg_right hsumy hz0
    calc |∑ i ∈ I, y i * (v i ⬝ᵥ z) ^ 2 - (∑ i ∈ I, y i) * (z ⬝ᵥ z)|
        ≤ |∑ i ∈ I, y i * (v i ⬝ᵥ z) ^ 2| + |(∑ i ∈ I, y i) * (z ⬝ᵥ z)| := abs_sub _ _
      _ ≤ Y * B * (z ⬝ᵥ z) + 2 * I.card * (z ⬝ᵥ z) := add_le_add hA1 hA2
      _ = (Y * B + 2 * I.card) * (z ⬝ᵥ z) := by ring
  have hr : 0 < (1 / d) * (Real.sqrt d)⁻¹ * (Y * B + 2 * I.card) := by
    have : 0 < Y * B := mul_pos (by positivity) hB
    have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd'
    positivity
  exact nucGe_of_certificate hr ⟨hsym, hqf⟩ hval

/-! ### The probabilistic wrapper: (44) ⇒ (48) -/

/-- WARNING (A04): the column bound `C² d log d` below is too strong (false w.h.p.); KS (44) is
`‖X_I‖_op² ≤ C² d (log d)²`. Use `KS44GoodLog2` / `ksSparseHyp_of_ks44Log2`
(tighter/exact_sparse_log2.lean). Kept only for backward compatibility.

KS (44) good event, sample-level: for every `|I| ≤ C₀ d log d`,
`‖Q_I - I‖_op ≤ C (log d)^{3/2}/√d` (written `C log d √(log d/d)`) and
`‖X_I‖_op² ≤ C² d log d`. -/
def KS44Good (C C0 : ℝ) (v : Fin m → Fin d → ℝ) : Prop :=
  ∀ I : Finset (Fin m), (I.card : ℝ) ≤ C0 * d * Real.log d →
    GramRIP v I (C * Real.log d * Real.sqrt (Real.log d / d)) ∧
      ColBound v I (C ^ 2 * d * Real.log d)

/-- **Named hypothesis (KS Proposition 3.1, (44)).** Its probabilistic content is ALPTJ's
restricted-isometry theorem for `Q_I` (KS (46)–(47)) and the operator-norm bound for `X_I`. -/
def KS44Hyp (m : ℕ → ℕ) : Prop :=
  ∀ C0 : ℝ, 0 < C0 → ∃ C : ℝ, 0 < C ∧
    Tendsto (fun d => stdGaussianSample d (m d) {v | ¬ KS44Good C C0 v}) atTop (𝓝 0)

theorem eventually_eps_small (C : ℝ) :
    ∀ᶠ d : ℕ in atTop, (C * Real.log d * Real.sqrt (Real.log d / d)) ^ 2 ≤ (1 / 2) ^ 2 ∧
      1 ≤ Real.log d := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun d : ℕ => C ^ 2 * (Real.log d ^ 3 / (1 * (d : ℝ) + 0))) atTop (𝓝 0) := by
    simpa using h.const_mul (C ^ 2)
  have hev := h2.eventually (ge_mem_nhds (show (0 : ℝ) < (1 / 2) ^ 2 by norm_num))
  filter_upwards [hev, eventually_ge_atTop 3] with d hd hd3
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hL : 1 ≤ Real.log d := by
    rw [Real.le_log_iff_exp_le hd0]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    linarith
  refine ⟨?_, hL⟩
  have hL0 : 0 ≤ Real.log d := by linarith
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hL0 hd0.le)]
  have : (C ^ 2 * Real.log d ^ 2 * (Real.log d / d)) = C ^ 2 * (Real.log d ^ 3 / (1 * (d : ℝ) + 0)) := by
    field_simp; ring
  rw [this]; exact hd

/-- Deterministic step for large `d`: `KS44Good C C₀ ⇒ SparseGood c C₀` with
`c = 1/(C² + 2C³√C₀ + 2C₀)`. -/
theorem sparseGood_of_ks44Good {C C0 : ℝ} (hC : 0 < C) (hC0 : 0 < C0) (hd : 0 < d)
    (hε : (C * Real.log d * Real.sqrt (Real.log d / d)) ^ 2 ≤ (1 / 2) ^ 2) (hL : 1 ≤ Real.log d)
    {v : Fin m → Fin d → ℝ} (hg : KS44Good C C0 v) :
    SparseGood (1 / (C ^ 2 + 2 * C ^ 3 * Real.sqrt C0 + 2 * C0)) C0 v := by
  intro x hx
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set L := Real.log d
  have hL0 : 0 ≤ L := by linarith
  set I := univ.filter fun i => x i ≠ 0
  have hI : (I.card : ℝ) ≤ C0 * d * L := hx
  have hsupp : ∀ i, i ∉ I → x i = 0 := fun i hi => by
    by_contra h; exact hi (by simp [I, h])
  obtain ⟨hQ, hX⟩ := hg I hI
  set ε := C * L * Real.sqrt (L / d)
  have hε0 : 0 ≤ ε := by positivity
  have hε2 : ε ≤ 1 / 2 := abs_le_of_sq_le_sq' hε (by norm_num) |>.2
  have hB : 0 < C ^ 2 * d * L := by positivity
  have hN := sparse_nucGe hd hε0 hε2 hB hQ hX hsupp
  refine nucGe_mono hN ?_
  -- compare the two scales
  set K := C ^ 2 + 2 * C ^ 3 * Real.sqrt C0 + 2 * C0
  have hK : 0 < K := by positivity
  have hes : ε * Real.sqrt I.card ≤ C * Real.sqrt C0 * L ^ 2 := by
    have h1 : Real.sqrt I.card ≤ Real.sqrt (C0 * d * L) := Real.sqrt_le_sqrt hI
    have h2 : Real.sqrt (L / d) * Real.sqrt (C0 * d * L) = Real.sqrt C0 * L := by
      rw [← Real.sqrt_mul (div_nonneg hL0 hd'.le)]
      rw [show L / d * (C0 * d * L) = C0 * L ^ 2 by field_simp]
      rw [Real.sqrt_mul hC0.le, Real.sqrt_sq hL0]
    calc ε * Real.sqrt I.card ≤ ε * Real.sqrt (C0 * d * L) := mul_le_mul_of_nonneg_left h1 hε0
      _ = C * L * (Real.sqrt (L / d) * Real.sqrt (C0 * d * L)) := by ring
      _ = C * Real.sqrt C0 * L ^ 2 := by rw [h2]; ring
  set r := (1 / (d : ℝ)) * (Real.sqrt d)⁻¹ *
    ((1 + 2 * ε * Real.sqrt I.card) * (C ^ 2 * d * L) + 2 * I.card)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd'
  have hr : r ≤ K * L ^ 4 / Real.sqrt d := by
    have hL1 : L ≤ L ^ 4 := by nlinarith [pow_le_pow_right₀ hL (by norm_num : 1 ≤ 4)]
    have hL3 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
    have hnum : (1 + 2 * ε * Real.sqrt I.card) * (C ^ 2 * d * L) + 2 * I.card ≤
        d * (K * L ^ 4) := by
      have a1 : (1 + 2 * ε * Real.sqrt I.card) * (C ^ 2 * d * L) ≤
          (1 + 2 * (C * Real.sqrt C0 * L ^ 2)) * (C ^ 2 * d * L) := by
        apply mul_le_mul_of_nonneg_right _ hB.le; linarith
      have a2 : (2 : ℝ) * I.card ≤ 2 * (C0 * d * L) := by linarith
      have e : (1 + 2 * (C * Real.sqrt C0 * L ^ 2)) * (C ^ 2 * d * L) + 2 * (C0 * d * L) =
          d * (C ^ 2 * L + 2 * C ^ 3 * Real.sqrt C0 * L ^ 3 + 2 * C0 * L) := by ring
      have b : C ^ 2 * L + 2 * C ^ 3 * Real.sqrt C0 * L ^ 3 + 2 * C0 * L ≤ K * L ^ 4 := by
        have s0 : 0 ≤ Real.sqrt C0 := Real.sqrt_nonneg _
        have : 0 ≤ C ^ 3 * Real.sqrt C0 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hL1 (sq_nonneg C),
          mul_le_mul_of_nonneg_left hL3 this, mul_le_mul_of_nonneg_left hL1 hC0.le]
      nlinarith [mul_le_mul_of_nonneg_left b hd'.le]
    calc r ≤ (1 / (d : ℝ)) * (Real.sqrt d)⁻¹ * (d * (K * L ^ 4)) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = K * L ^ 4 / Real.sqrt d := by field_simp
  have hr0 : 0 < r := by
    have : 0 < 1 + 2 * ε * Real.sqrt I.card := by positivity
    positivity
  have hl1 : 0 ≤ l1 x := sum_nonneg fun _ _ => abs_nonneg _
  have hL4 : 0 < L ^ 4 := by positivity
  rw [div_eq_mul_inv (l1 x) r]
  calc 1 / K * (Real.sqrt d / L ^ 4) * l1 x = l1 x * (K * L ^ 4 / Real.sqrt d)⁻¹ := by
        field_simp
    _ ≤ l1 x * r⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ hl1
        exact inv_anti₀ hr0 hr

/-- **KS Proposition 3.3 from (44):** `KS44Hyp m → KSSparseHyp m` for every `m`. -/
theorem ksSparseHyp_of_ks44 {m : ℕ → ℕ} (h44 : KS44Hyp m) : KSSparseHyp m := by
  intro C0 hC0
  obtain ⟨C, hC, hT⟩ := h44 C0 hC0
  refine ⟨1 / (C ^ 2 + 2 * C ^ 3 * Real.sqrt C0 + 2 * C0), by positivity, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_eps_small C, eventually_ge_atTop 1] with d hd hd1
  refine measure_mono fun v hv => ?_
  simp only [Set.mem_ofPred_eq] at hv ⊢
  exact fun hg => hv (sparseGood_of_ks44Good hC hC0 hd1 hd.1 hd.2 hg)

end EllipsoidFitting.TighterWindow
