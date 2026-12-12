import Mathlib
import tighter.exact_lighttail

/-!
# KS (54)/(58): an off-diagonal block has nuclear norm at most half of the whole (worker A11)

For a symmetric `M : Mat d` and disjoint index embeddings `eU : Fin p → Fin d`,
`eJ : Fin q → Fin d`, the `U × J` block `M_{UJ}` satisfies `‖M_{UJ}‖_* ≤ ‖M‖_* / 2`, in the dual
(rectangular-certificate) form: `NucLe M s → RectNucLe (offBlock eU eJ M) (s / 2)`.
This is the bridge from `KSFixedPairHyp`'s event `{NucLe (adjMap v (h + t)) (2γd)}` to the
rectangular block events of the sequential block-revealing argument (KS Section 3.5).
-/

open Matrix Finset

namespace EllipsoidFitting.TighterWindow

open EllipsoidFitting

variable {d p q : ℕ}

/-- `‖Δ‖_op ≤ 1` for a rectangular `Δ : q × p`, in dot-product form. -/
def RectOpLe (Δ : Matrix (Fin q) (Fin p) ℝ) : Prop :=
  ∀ x : Fin p → ℝ, (Δ *ᵥ x) ⬝ᵥ (Δ *ᵥ x) ≤ x ⬝ᵥ x

/-- `‖B‖_* ≤ s` for a rectangular `B : p × q`, in dual form. -/
def RectNucLe (B : Matrix (Fin p) (Fin q) ℝ) (s : ℝ) : Prop :=
  ∀ Δ : Matrix (Fin q) (Fin p) ℝ, RectOpLe Δ → (Δ * B).trace ≤ s

/-- The `U × J` block. -/
def offBlock (eU : Fin p → Fin d) (eJ : Fin q → Fin d) (M : Mat d) : Matrix (Fin p) (Fin q) ℝ :=
  fun a b => M (eU a) (eJ b)

/-- The symmetric lift of a rectangular certificate. -/
noncomputable def liftCert (eU : Fin p → Fin d) (eJ : Fin q → Fin d)
    (Δ : Matrix (Fin q) (Fin p) ℝ) : Mat d :=
  fun i j => ∑ a, ∑ b, Δ b a * ((if i = eJ b ∧ j = eU a then 1 else 0) +
    (if i = eU a ∧ j = eJ b then 1 else 0))

theorem sum_ite_pair (f : Fin d → Fin d → ℝ) (x y : Fin d) :
    ∑ i, ∑ j, f i j * (if i = x ∧ j = y then (1 : ℝ) else 0) = f x y := by
  simp [ite_and]

theorem sum_mul_liftCert (eU : Fin p → Fin d) (eJ : Fin q → Fin d)
    (Δ : Matrix (Fin q) (Fin p) ℝ) (f : Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, f i j * liftCert eU eJ Δ i j =
      ∑ a, ∑ b, Δ b a * (f (eJ b) (eU a) + f (eU a) (eJ b)) := by
  have h : ∀ i j, f i j * liftCert eU eJ Δ i j = ∑ a, ∑ b, Δ b a *
      (f i j * (if i = eJ b ∧ j = eU a then (1 : ℝ) else 0) +
        f i j * (if i = eU a ∧ j = eJ b then (1 : ℝ) else 0)) := by
    intro i j
    unfold liftCert
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [h]
  set g : Fin d → Fin d → Fin p → Fin q → ℝ := fun i j a b => Δ b a *
      (f i j * (if i = eJ b ∧ j = eU a then (1 : ℝ) else 0) +
        f i j * (if i = eU a ∧ j = eJ b then (1 : ℝ) else 0)) with hg
  have swap : ∑ i, ∑ j, ∑ a, ∑ b, g i j a b = ∑ a, ∑ b, ∑ i, ∑ j, g i j a b := by
    calc ∑ i, ∑ j, ∑ a, ∑ b, g i j a b = ∑ i, ∑ a, ∑ j, ∑ b, g i j a b :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ j, ∑ b, g i j a b := Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, g i j a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ i, ∑ j, g i j a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [swap]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [hg, ← Finset.mul_sum, Finset.sum_add_distrib, sum_ite_pair]

theorem liftCert_isSymm (eU : Fin p → Fin d) (eJ : Fin q → Fin d)
    (Δ : Matrix (Fin q) (Fin p) ℝ) : (liftCert eU eJ Δ).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  simp only [transpose_apply, liftCert]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [add_comm]
  congr 2 <;> exact if_congr and_comm rfl rfl

theorem sum_comp_add_le {eU : Fin p → Fin d} {eJ : Fin q → Fin d}
    (hU : Function.Injective eU) (hJ : Function.Injective eJ) (hUJ : ∀ a b, eU a ≠ eJ b)
    (g : Fin d → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ a, g (eU a) + ∑ b, g (eJ b) ≤ ∑ i, g i := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (fun x _ y _ h => hU h),
    ← Finset.sum_image (s := Finset.univ) (fun x _ y _ h => hJ h)]
  have hdisj : Disjoint (Finset.univ.image eU) (Finset.univ.image eJ) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hj
    exact hUJ a b hb.symm
  rw [← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hg i

theorem qfBound_liftCert {eU : Fin p → Fin d} {eJ : Fin q → Fin d}
    (hU : Function.Injective eU) (hJ : Function.Injective eJ) (hUJ : ∀ a b, eU a ≠ eJ b)
    {Δ : Matrix (Fin q) (Fin p) ℝ} (hΔ : RectOpLe Δ) : QFBound (liftCert eU eJ Δ) 1 := by
  refine ⟨liftCert_isSymm eU eJ Δ, fun z => ?_⟩
  set x : Fin p → ℝ := fun a => z (eU a)
  set y : Fin q → ℝ := fun b => z (eJ b)
  set w := Δ *ᵥ x
  have hq : z ⬝ᵥ (liftCert eU eJ Δ *ᵥ z) = 2 * (y ⬝ᵥ w) := by
    have e1 : z ⬝ᵥ (liftCert eU eJ Δ *ᵥ z) =
        ∑ i, ∑ j, (z i * z j) * liftCert eU eJ Δ i j := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e1, sum_mul_liftCert]
    simp only [y, w, x, dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have hxy : x ⬝ᵥ x + y ⬝ᵥ y ≤ z ⬝ᵥ z := by
    simpa [dotProduct, x, y] using sum_comp_add_le hU hJ hUJ (fun i => z i * z i)
      (fun i => mul_self_nonneg _)
  have hw := hΔ x
  have h1 : 0 ≤ (y - w) ⬝ᵥ (y - w) := dot_self_nonneg _
  have h2 : 0 ≤ (y + w) ⬝ᵥ (y + w) := dot_self_nonneg _
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at h1 h2
  rw [dotProduct_comm w y] at h1 h2
  rw [hq, one_mul, abs_le]
  constructor <;> nlinarith

/-- **KS (54)/(58), dual form.** For symmetric `M`, `‖M_{UJ}‖_* ≤ ‖M‖_* / 2`. -/
theorem rectNucLe_offBlock {eU : Fin p → Fin d} {eJ : Fin q → Fin d}
    (hU : Function.Injective eU) (hJ : Function.Injective eJ) (hUJ : ∀ a b, eU a ≠ eJ b)
    {M : Mat d} (hM : M.IsSymm) {s : ℝ} (hs : NucLe M s) :
    RectNucLe (offBlock eU eJ M) (s / 2) := by
  intro Δ hΔ
  have h := hs _ (qfBound_liftCert hU hJ hUJ hΔ)
  rw [frobInner_eq_sum, sum_mul_liftCert eU eJ Δ (fun i j => M i j)] at h
  have e : (Δ * offBlock eU eJ M).trace = ∑ a, ∑ b, Δ b a * M (eU a) (eJ b) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, offBlock]
    exact Finset.sum_comm
  have e2 : ∑ a, ∑ b, Δ b a * (M (eJ b) (eU a) + M (eU a) (eJ b)) =
      2 * ∑ a, ∑ b, Δ b a * M (eU a) (eJ b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hM.apply (eU a) (eJ b)]; ring
  rw [e2] at h
  rw [e]; linarith

theorem adjMap_isSymm {m : ℕ} (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) :
    (adjMap v x).IsSymm := by
  unfold adjMap Matrix.IsSymm
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul]
  exact congrArg _ (feature_isSymm (v i))

/-- The event of `KSFixedPairHyp` forces every off-diagonal block to be small:
`‖L*(h+t)‖_* ≤ 2γd ⟹ ‖(L*(h+t))_{UJ}‖_* ≤ γd`. -/
theorem rectNucLe_offBlock_adjMap {m : ℕ} {eU : Fin p → Fin d} {eJ : Fin q → Fin d}
    (hU : Function.Injective eU) (hJ : Function.Injective eJ) (hUJ : ∀ a b, eU a ≠ eJ b)
    (v : Fin m → Fin d → ℝ) (x : Fin m → ℝ) {γ : ℝ}
    (h : NucLe (adjMap v x) (2 * γ * d)) :
    RectNucLe (offBlock eU eJ (adjMap v x)) (γ * d) := by
  have := rectNucLe_offBlock hU hJ hUJ (adjMap_isSymm v x) h
  simpa [mul_assoc, mul_div_assoc] using this

end EllipsoidFitting.TighterWindow
