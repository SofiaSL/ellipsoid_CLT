import graph.cactus
import random_matrix.hermite_contractions

/-!
# Hermite wick

This module collects the following parts, each in its own section:

- `wick_pairings`: Deleting a distinguished pair from a colored involution
- `hermite_wick`: The full Gaussian Hermite Wick expansion
-/

/-! ## `wick_pairings` -/

section

/-! # Deleting a distinguished pair from a colored involution -/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.Wick

/-- An involution pairing slots of different colors. -/
def Pairing {α ι : Type*} (color : α → ι) :=
  {e : Equiv.Perm α // (∀ x, e (e x) = x) ∧ (∀ x, color (e x) ≠ color x)}

instance {α ι : Type*} [Finite α] (color : α → ι) : Finite (Pairing color) := by
  let := Fintype.ofFinite α
  unfold Pairing
  infer_instance

@[ext] theorem Pairing.ext {α ι : Type*} {color : α → ι}
    {p q : Pairing color} (h : ∀ x, p.val x = q.val x) : p = q :=
  Subtype.ext (Equiv.ext h)

/-- The slots remaining after deleting the distinguished slot and its partner. -/
abbrev Remaining {α : Type*} (a b : α) := {x : α // x ≠ a ∧ x ≠ b}

private theorem maps_remaining {α ι : Type*} {color : α → ι}
    (p : Pairing color) {a b : α} (hab : p.val a = b) (x : Remaining a b) :
    p.val x ≠ a ∧ p.val x ≠ b := by
  have hba : p.val b = a := by rw [← hab]; exact p.property.1 a
  constructor
  · intro h
    apply x.property.2
    calc
      (x : α) = p.val (p.val x) := (p.property.1 x).symm
      _ = p.val a := congrArg p.val h
      _ = b := hab
  · intro h
    apply x.property.1
    calc
      (x : α) = p.val (p.val x) := (p.property.1 x).symm
      _ = p.val b := congrArg p.val h
      _ = a := hba

def remove {α ι : Type*} {color : α → ι}
    (p : Pairing color) {a b : α} (hab : p.val a = b) :
    Pairing (fun x : Remaining a b => color x) := by
  let f : Remaining a b → Remaining a b :=
    fun x => ⟨p.val x, maps_remaining p hab x⟩
  have hf : ∀ x, f (f x) = x := fun x => Subtype.ext (p.property.1 x)
  exact ⟨⟨f, f, hf, hf⟩, hf, fun x => p.property.2 x⟩

@[simp] theorem remove_apply_val {α ι : Type*} {color : α → ι}
    (p : Pairing color) {a b : α} (hab : p.val a = b) (x : Remaining a b) :
    ((remove p hab).val x : α) = p.val x := rfl

noncomputable def insertMap {α ι : Type*} {color : α → ι}
    (a b : α) (q : Pairing (fun x : Remaining a b => color x)) (x : α) : α :=
  if ha : x = a then b else if hb : x = b then a else q.val ⟨x, ha, hb⟩

@[simp] theorem insertMap_left {α ι : Type*} {color : α → ι}
    (a b : α) (q : Pairing (fun x : Remaining a b => color x)) :
    insertMap a b q a = b := by simp [insertMap]

@[simp] theorem insertMap_right {α ι : Type*} {color : α → ι}
    {a b : α} (hab : a ≠ b) (q : Pairing (fun x : Remaining a b => color x)) :
    insertMap a b q b = a := by simp [insertMap, hab.symm]

@[simp] theorem insertMap_remaining {α ι : Type*} {color : α → ι}
    {a b : α} (q : Pairing (fun x : Remaining a b => color x)) (x : Remaining a b) :
    insertMap a b q x = q.val x := by simp [insertMap, x.property.1, x.property.2]

noncomputable def insert {α ι : Type*} {color : α → ι}
    {a b : α} (hc : color b ≠ color a)
    (q : Pairing (fun x : Remaining a b => color x)) : Pairing color := by
  classical
  have hab : a ≠ b := fun h => hc (congrArg color h.symm)
  have hinv : ∀ x, insertMap a b q (insertMap a b q x) = x := by
    intro x
    by_cases ha : x = a
    · subst x; simp [hab]
    by_cases hb : x = b
    · subst x; simp [hab]
    let y : Remaining a b := ⟨x, ha, hb⟩
    change insertMap a b q (insertMap a b q y) = (y : α)
    rw [insertMap_remaining, insertMap_remaining]
    exact congrArg Subtype.val (q.property.1 y)
  have hcolor : ∀ x, color (insertMap a b q x) ≠ color x := by
    intro x
    by_cases ha : x = a
    · subst x; simpa using hc
    by_cases hb : x = b
    · subst x; simpa [hab] using hc.symm
    let y : Remaining a b := ⟨x, ha, hb⟩
    change color (insertMap a b q y) ≠ color y
    rw [insertMap_remaining]
    exact q.property.2 y
  exact ⟨⟨insertMap a b q, insertMap a b q, hinv, hinv⟩, hinv, hcolor⟩

@[simp] theorem insert_apply {α ι : Type*} {color : α → ι}
    {a b : α} (hc : color b ≠ color a)
    (q : Pairing (fun x : Remaining a b => color x)) (x : α) :
    (insert hc q).val x = insertMap a b q x := rfl

def partner {α ι : Type*} {color : α → ι} (a : α) (p : Pairing color) :
    {b : α // color b ≠ color a} := ⟨p.val a, p.property.2 a⟩

noncomputable def fiberEquiv {α ι : Type*} (color : α → ι) (a : α)
    (b : {b : α // color b ≠ color a}) :
    {p : Pairing color // partner a p = b} ≃
      Pairing (fun x : Remaining a b.val => color x) where
  toFun p := remove p.val (congrArg Subtype.val p.property)
  invFun q := ⟨insert b.property q, Subtype.ext (insertMap_left a b q)⟩
  left_inv p := by
    apply Subtype.ext
    apply Pairing.ext
    intro x
    have hp : p.val.val a = b.val := congrArg Subtype.val p.property
    have hab : a ≠ b.val := fun h => b.property (congrArg color h.symm)
    have hba : p.val.val b.val = a := by rw [← hp]; exact p.val.property.1 a
    by_cases ha : x = a
    · subst x; simpa using hp.symm
    by_cases hb : x = b.val
    · subst x; simpa [hab] using hba.symm
    let y : Remaining a b.val := ⟨x, ha, hb⟩
    change (insert b.property (remove p.val hp)).val y = p.val.val y
    rw [insert_apply, insertMap_remaining, remove_apply_val]
  right_inv q := by
    apply Pairing.ext
    intro x
    apply Subtype.ext
    change (insert b.property q).val x = (q.val x : α)
    rw [insert_apply, insertMap_remaining]

/-- Choose the partner of a distinguished slot and delete that pair. -/
noncomputable def deletionEquiv {α ι : Type*} (color : α → ι) (a : α) :
    Pairing color ≃ Σ b : {b : α // color b ≠ color a},
      Pairing (fun x : Remaining a b.val => color x) :=
  (Equiv.sigmaFiberEquiv (partner (color := color) a)).symm.trans
    (Equiv.sigmaCongrRight fun b => fiberEquiv color a b)

/-- The exact restricted-pairing cardinality recurrence, with every possible
partner counted once. -/
theorem card_eq_sum {α ι : Type*} [Fintype α] (color : α → ι) (a : α) :
    Nat.card (Pairing color) =
      ∑ b : {b : α // color b ≠ color a},
        Nat.card (Pairing (fun x : Remaining a b.val => color x)) := by
  rw [Nat.card_congr (deletionEquiv color a), Nat.card_sigma]

end EllipsoidFitting.Graph.Wick

end

/-! ## `hermite_wick` -/

section

/-! # The full Gaussian Hermite Wick expansion -/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.Wick

noncomputable def fiberCount {α ι : Type*} [Fintype α] (color : α → ι) (i : ι) : ℕ :=
  Fintype.card {x : α // color x = i}

noncomputable def hermiteProduct {α ι : Type*} [Fintype α] [Fintype ι]
    (d : ℕ) (color : α → ι) : ℝ[X] :=
  ∏ i, sampleHermite d (fiberCount color i)

theorem fiberCount_remaining {α ι : Type*} [Fintype α] (color : α → ι)
    {a b : α} (hab : a ≠ b) (i : ι) :
    fiberCount (fun x : Remaining a b => color x) i =
      fiberCount color i - (if color a = i then 1 else 0) -
        (if color b = i then 1 else 0) := by
  classical
  let s := Finset.univ.filter (fun x : α => color x = i)
  let e : {x : Remaining a b // color x = i} ≃ ↑((s.erase a).erase b) :=
    { toFun := fun x => ⟨x.val.val, Finset.mem_erase.mpr ⟨x.val.property.2,
        Finset.mem_erase.mpr ⟨x.val.property.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩⟩⟩
      invFun := fun x => ⟨⟨x.val,
        (Finset.mem_erase.mp (Finset.mem_erase.mp x.property).2).1,
        (Finset.mem_erase.mp x.property).1⟩,
        (Finset.mem_filter.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp x.property).2).2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext (by rfl) }
  have he : fiberCount (fun x : Remaining a b => color x) i =
      ((s.erase a).erase b).card := by
    unfold fiberCount
    calc
      _ = Fintype.card ↑((s.erase a).erase b) := Fintype.card_congr e
      _ = _ := Fintype.card_coe _
  rw [he, Finset.card_erase_eq_ite, Finset.card_erase_eq_ite]
  by_cases ha : color a = i <;> by_cases hb : color b = i <;>
    simp [s, ha, hb, hab.symm, fiberCount, Fintype.card_subtype]

theorem card_remaining {α : Type*} [Fintype α] {a b : α} (hab : a ≠ b) :
    Fintype.card (Remaining a b) = Fintype.card α - 2 := by
  have h := fiberCount_remaining (fun _ : α => ()) hab ()
  simpa [fiberCount, Nat.sub_sub] using h

private theorem prod_isolate {ι R : Type*} [Fintype ι] [CommMonoid R]
    (f : ι → R) (i : ι) :
    (∏ j, f j) = f i * ∏ j : {j : ι // j ≠ i}, f j := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  congr 1
  exact Finset.prod_subtype (Finset.univ.erase i) (fun j => by simp) f

private theorem hermiteProduct_remaining {α ι : Type*} [Fintype α] [Fintype ι]
    (d : ℕ) (color : α → ι) (a : α) (b : {b : α // color b ≠ color a}) :
    hermiteProduct d (fun x : Remaining a b.val => color x) =
      sampleHermite d (fiberCount color (color a) - 1) *
        sampleHermite d (fiberCount color (color b.val) - 1) *
        ∏ j ∈ (Finset.univ : Finset {j : ι // j ≠ color a}).erase
          ⟨color b.val, b.property⟩, sampleHermite d (fiberCount color j.val) := by
  classical
  have hab : a ≠ b.val := fun h => b.property (congrArg color h.symm)
  let j : {j : ι // j ≠ color a} := ⟨color b.val, b.property⟩
  unfold hermiteProduct
  rw [prod_isolate _ (color a)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have ha : fiberCount (fun x : Remaining a b.val => color x) (color a) =
      fiberCount color (color a) - 1 := by
    rw [fiberCount_remaining color hab]
    simp [b.property]
  have hb : fiberCount (fun x : Remaining a b.val => color x) j.val =
      fiberCount color (color b.val) - 1 := by
    rw [fiberCount_remaining color hab]
    simp [j, b.property.symm]
  rw [ha, hb, ← mul_assoc]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
  have hlb : color b.val ≠ l.val := fun h => hlj (Subtype.ext h.symm)
  rw [fiberCount_remaining color hab]
  simp [l.property.symm, hlb]

private theorem sum_partners {α ι : Type*} [Fintype α] [Fintype ι]
    (color : α → ι) (a : α) (F : {j : ι // j ≠ color a} → ℝ) :
    (∑ b : {b : α // color b ≠ color a}, F ⟨color b.val, b.property⟩) =
      ∑ j : {j : ι // j ≠ color a}, (fiberCount color j.val : ℝ) * F j := by
  classical
  let g : {b : α // color b ≠ color a} → {j : ι // j ≠ color a} :=
    fun b => ⟨color b.val, b.property⟩
  rw [← Fintype.sum_fiberwise' g F]
  apply Finset.sum_congr rfl
  intro j _
  have he : Fintype.card {b : {b : α // color b ≠ color a} // g b = j} =
      fiberCount color j.val := by
    let e : {b : {b : α // color b ≠ color a} // g b = j} ≃
        {b : α // color b = j.val} :=
      { toFun := fun b => ⟨b.val.val, congrArg Subtype.val b.property⟩
        invFun := fun b => ⟨⟨b.val, by rw [b.property]; exact j.property⟩,
          Subtype.ext b.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.card_congr e
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he]

/-- Removing one distinguished slot contracts it with every slot of a different
color, counted separately. -/
theorem gaussianIntegral_recurrence {α ι : Type*} [Fintype α] [Fintype ι]
    (d : ℕ) (color : α → ι) (a : α) :
    gaussianIntegral (d : ℝ≥0)⁻¹ (hermiteProduct d color) =
      (d : ℝ)⁻¹ * ∑ b : {b : α // color b ≠ color a},
        gaussianIntegral (d : ℝ≥0)⁻¹
          (hermiteProduct d (fun x : Remaining a b.val => color x)) := by
  classical
  have hpos : 0 < fiberCount color (color a) :=
    Fintype.card_pos_iff.mpr ⟨⟨a, rfl⟩⟩
  let J := {j : ι // j ≠ color a}
  let k : J → ℕ := fun j => fiberCount color j.val
  have hp : hermiteProduct d color =
      sampleHermite d (fiberCount color (color a) - 1 + 1) *
        ∏ j : J, sampleHermite d (k j) := by
    unfold hermiteProduct
    rw [Nat.sub_add_cancel (by omega : 1 ≤ fiberCount color (color a))]
    exact prod_isolate _ (color a)
  let F : J → ℝ := fun j => gaussianIntegral (d : ℝ≥0)⁻¹
    (sampleHermite d (fiberCount color (color a) - 1) * sampleHermite d (k j - 1) *
      ∏ l ∈ Finset.univ.erase j, sampleHermite d (k l))
  have hsum :
      (∑ b : {b : α // color b ≠ color a}, gaussianIntegral (d : ℝ≥0)⁻¹
        (hermiteProduct d (fun x : Remaining a b.val => color x))) =
      ∑ j : J, (fiberCount color j.val : ℝ) * F j := by
    calc
      _ = ∑ b : {b : α // color b ≠ color a}, F ⟨color b.val, b.property⟩ := by
        apply Finset.sum_congr rfl
        intro b _
        rw [hermiteProduct_remaining d color a b]
      _ = _ := sum_partners color a F
  rw [hp, gaussianIntegral_hermite_product_succ, hsum]
  simp only [F, k]
  congr!

private theorem card_pairing_empty {α ι : Type*} [IsEmpty α] (color : α → ι) :
    Nat.card (Pairing color) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun p q => Pairing.ext (fun x => isEmptyElim x)⟩, ?_⟩
  exact ⟨⟨Equiv.refl α, (fun x => isEmptyElim x), (fun x => isEmptyElim x)⟩⟩

private theorem two_le_card {α : Type*} [Fintype α] {a b : α} (hab : a ≠ b) :
    2 ≤ Fintype.card α := by
  have h : 1 < (Finset.univ : Finset α).card :=
    Finset.one_lt_card.mpr ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, hab⟩
  have hlt : 1 < Fintype.card α := by simpa using h
  omega

private theorem gaussianIntegral_by_card {ι : Type*} [Fintype ι] (d N : ℕ) :
    ∀ (α : Type*) [Fintype α], Fintype.card α = N → ∀ color : α → ι,
      gaussianIntegral (d : ℝ≥0)⁻¹ (hermiteProduct d color) =
        (Nat.card (Pairing color) : ℝ) * (d : ℝ)⁻¹ ^ (N / 2) := by
  classical
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro α _ hcard color
    by_cases hzero : N = 0
    · let : IsEmpty α := Fintype.card_eq_zero_iff.mp (hcard.trans hzero)
      have hz (i : ι) : fiberCount color i = 0 := by simp [fiberCount]
      simp [hermiteProduct, hz, card_pairing_empty, hzero]
    have hpos : 0 < Fintype.card α := by omega
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
    rw [gaussianIntegral_recurrence d color a]
    calc
      _ = (d : ℝ)⁻¹ * ∑ b : {b : α // color b ≠ color a},
          (Nat.card (Pairing (fun x : Remaining a b.val => color x)) : ℝ) *
            (d : ℝ)⁻¹ ^ (Fintype.card (Remaining a b.val) / 2) := by
        congr 1
        apply Finset.sum_congr rfl
        intro b _
        apply ih (Fintype.card (Remaining a b.val))
        · have hlt : Fintype.card (Remaining a b.val) < Fintype.card α :=
            Fintype.card_subtype_lt (x := a) (by simp)
          omega
        · rfl
      _ = ∑ b : {b : α // color b ≠ color a},
          (Nat.card (Pairing (fun x : Remaining a b.val => color x)) : ℝ) *
            (d : ℝ)⁻¹ ^ (N / 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        have hab : a ≠ b.val := fun h => b.property (congrArg color h.symm)
        have hN : 2 ≤ N := by have := two_le_card hab; omega
        rw [card_remaining hab, hcard,
          show N / 2 = (N - 2) / 2 + 1 by omega, pow_succ]
        ring
      _ = (Nat.card (Pairing color) : ℝ) * (d : ℝ)⁻¹ ^ (N / 2) := by
        rw [← Finset.sum_mul, card_eq_sum color a]
        simp only [Nat.cast_sum]

/-- The Wick formula for arbitrary finite colored slots. -/
theorem gaussianIntegral_hermiteProduct {α ι : Type*} [Fintype α] [Fintype ι]
    (d : ℕ) (color : α → ι) :
    gaussianIntegral (d : ℝ≥0)⁻¹ (hermiteProduct d color) =
      (Nat.card (Pairing color) : ℝ) * (d : ℝ)⁻¹ ^ (Fintype.card α / 2) :=
  gaussianIntegral_by_card d (Fintype.card α) α rfl color

/-- The exact full finite-family Hermite Wick formula, with pairings represented
by their fixed-point-free involutions on the original sigma type of slots. -/
theorem hermite_product_wick_expansion_fintype {ι : Type*} [Fintype ι]
    (d : ℕ) (k : ι → ℕ) :
    (∫ x : ℝ, ∏ i, (sampleHermite d (k i)).eval x
      ∂gaussianReal 0 (d : ℝ≥0)⁻¹) =
      (Nat.card (Pairing (fun s : Σ i : ι, Fin (k i) => s.1)) : ℝ) *
        (d : ℝ)⁻¹ ^ ((∑ i, k i) / 2) := by
  classical
  let color : (Σ i : ι, Fin (k i)) → ι := fun s => s.1
  have hc (i : ι) : fiberCount color i = k i := by
    let e : {s : Σ j : ι, Fin (k j) // color s = i} ≃ Fin (k i) :=
      { toFun := fun s => by rcases s with ⟨⟨j, l⟩, h⟩; cases h; exact l
        invFun := fun l => ⟨⟨i, l⟩, rfl⟩
        left_inv := by rintro ⟨⟨j, l⟩, h⟩; cases h; rfl
        right_inv := fun _ => rfl }
    unfold fiberCount
    rw [← Nat.card_eq_fintype_card]
    simpa using Nat.card_congr e
  have h := gaussianIntegral_hermiteProduct d color
  simpa [hermiteProduct, hc, gaussianIntegral, eval_prod,
    Fintype.card_sigma, color] using h

/-- The original finite-index formulation used by the graph-estimate scaffold. -/
theorem hermite_product_wick_expansion (d n : ℕ) (k : Fin n → ℕ) :
    (∫ x : ℝ, ∏ i, (sampleHermite d (k i)).eval x
      ∂gaussianReal 0 (d : ℝ≥0)⁻¹) =
      (Nat.card (Pairing (fun s : Σ i : Fin n, Fin (k i) => s.1)) : ℝ) *
        (d : ℝ)⁻¹ ^ ((∑ i, k i) / 2) :=
  hermite_product_wick_expansion_fintype d k

/-- Every finite-family scalar Hermite-product expectation is nonnegative. -/
theorem integral_hermite_product_nonneg {ι : Type*} [Fintype ι]
    (d : ℕ) (k : ι → ℕ) :
    0 ≤ ∫ x : ℝ, ∏ i, (sampleHermite d (k i)).eval x
      ∂gaussianReal 0 (d : ℝ≥0)⁻¹ := by
  rw [hermite_product_wick_expansion_fintype]
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d)) _)

end EllipsoidFitting.Graph.Wick

end
