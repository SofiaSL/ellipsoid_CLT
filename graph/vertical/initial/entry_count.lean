import graph.vertical.initial.mp_defect
import graph.vertical.initial.global.pairing

/-!
# Entry count

This module collects the following parts, each in its own section:

- `child_pairing_transport`: Actual global Wick pairings on original proper child slots
- `wick_normalization`: Exact shared Gaussian normalization of all initial collision sectors
- `entry_count`: Actual marked-entry moments as finite global Wick counts
-/

/-! ## `child_pairing_transport` -/

section

/-!
# Actual global Wick pairings on original proper child slots

The active-slot equivalence conjugates the actual mate permutation. Injective
factor-color transport preserves the exclusion of Hermite self-contractions,
and actual numerical sample-coordinate labels are unchanged. This applies to
one initial collision and to arbitrary collections of original copies.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.InitialWrapHermite.ChildTransport

open Quantitative

private def colorPairingEquiv {A I J : Type*} (c : A → I) (e : A → J)
    (h : ∀ x y, e x = e y ↔ c x = c y) : Wick.Pairing c ≃ Wick.Pairing e :=
  Equiv.subtypeEquivRight (fun P => by
    constructor
    · rintro ⟨hi,hn⟩
      exact ⟨hi,fun x hx => hn x ((h (P x) x).mp hx)⟩
    · rintro ⟨hi,hn⟩
      exact ⟨hi,fun x hx => hn x ((h (P x) x).mpr hx)⟩)

private def pairingSlotsEquiv {F G : Type*} {r : F → ℕ} {s : G → ℕ}
    (E : GlobalSlots r ≃ GlobalSlots s)
    (hc : ∀ x y, (E x).1 = (E y).1 ↔ x.1 = y.1) :
    Wick.Pairing (fun x : GlobalSlots r => x.1) ≃
      Wick.Pairing (fun x : GlobalSlots s => x.1) :=
  (colorPairingEquiv (fun x : GlobalSlots r => x.1)
    (fun x : GlobalSlots r => (E x).1) hc).trans
      (Wick.slotPairingEquiv E (fun x : GlobalSlots s => x.1))

private theorem pairingSlotsEquiv_mate {F G : Type*} {r : F → ℕ} {s : G → ℕ}
    (E : GlobalSlots r ≃ GlobalSlots s)
    (hc : ∀ x y, (E x).1 = (E y).1 ↔ x.1 = y.1)
    (P : Wick.Pairing (fun x : GlobalSlots r => x.1)) (x : GlobalSlots r) :
    (pairingSlotsEquiv E hc P).val (E x) = E (P.val x) :=
  Wick.slotPairingEquiv_apply E (fun x : GlobalSlots s => x.1)
    (colorPairingEquiv (fun x : GlobalSlots r => x.1)
      (fun x : GlobalSlots r => (E x).1) hc P) x

/-- Structural slot and color equalities transport genuine global coordinate
pairings. This requires no graph admissibility or pairing-count premise. -/
def globalPairingEquivOfSlots {F G : Type*} (r : F → ℕ) (s : G → ℕ) {d m : ℕ}
    (labelF : F → Fin m × Fin d) (labelG : G → Fin m × Fin d)
    (E : GlobalSlots r ≃ GlobalSlots s)
    (hc : ∀ x y, (E x).1 = (E y).1 ↔ x.1 = y.1)
    (hl : ∀ x, labelG (E x).1 = labelF x.1) :
    GlobalNumericPairing r labelF ≃ GlobalNumericPairing s labelG := by
  refine Equiv.subtypeEquiv (pairingSlotsEquiv E hc) ?_
  intro P
  constructor
  · intro hp y
    obtain ⟨x,rfl⟩ := E.surjective y
    change labelG ((pairingSlotsEquiv E hc P).val (E x)).1 = labelG (E x).1
    rw [pairingSlotsEquiv_mate, hl, hl]
    exact hp x
  · intro hq x
    have hx := hq (E x)
    change labelG ((pairingSlotsEquiv E hc P).val (E x)).1 = labelG (E x).1 at hx
    rw [pairingSlotsEquiv_mate, hl, hl] at hx
    exact hx

/-- Actual mate transport, exposed for the subsequent marked-class count. -/
theorem globalPairingEquivOfSlots_mate {F G : Type*} (r : F → ℕ) (s : G → ℕ)
    {d m : ℕ} (labelF : F → Fin m × Fin d) (labelG : G → Fin m × Fin d)
    (E : GlobalSlots r ≃ GlobalSlots s)
    (hc : ∀ x y, (E x).1 = (E y).1 ↔ x.1 = y.1)
    (hl : ∀ x, labelG (E x).1 = labelF x.1)
    (P : GlobalNumericPairing r labelF) (x : GlobalSlots r) :
    (globalPairingEquivOfSlots r s labelF labelG E hc hl P).val.val (E x) =
      E (P.val.val x) :=
  pairingSlotsEquiv_mate E hc P.val x

noncomputable def childGlobalNumericPairingEquiv {n d m : ℕ}
    (ts : Fin (n + 2) → DerivationTree) (k : Fin 5) (a : Fin m)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) (i j : Fin d) :
    GlobalNumericPairing (degree ts k) (coordinate ts a s c i j) ≃
      GlobalNumericPairing (InitialWrapHermite.degree (source ts) k)
        (InitialWrapHermite.coordinate (source ts) a s c i j) :=
  globalPairingEquivOfSlots _ _ _ _ (activeSlotEquiv ts k)
    (activeSlotEquiv_color_eq_iff ts k) (activeSlotEquiv_coordinate ts k a s c i j)

theorem childGlobalNumericPairingEquiv_mate {n d m : ℕ}
    (ts : Fin (n + 2) → DerivationTree) (k : Fin 5) (a : Fin m)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) (i j : Fin d)
    (P : GlobalNumericPairing (degree ts k) (coordinate ts a s c i j))
    (x : Slots ts k) :
    (childGlobalNumericPairingEquiv ts k a s c i j P).val.val (activeSlotEquiv ts k x) =
      activeSlotEquiv ts k (P.val.val x) :=
  globalPairingEquivOfSlots_mate _ _ _ _ _ _ _ P x

theorem childGlobalNumericPairing_card_eq {n d m : ℕ}
    (ts : Fin (n + 2) → DerivationTree) (k : Fin 5) (a : Fin m)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) (i j : Fin d) :
    Nat.card (GlobalNumericPairing (degree ts k) (coordinate ts a s c i j)) =
      Nat.card (GlobalNumericPairing (InitialWrapHermite.degree (source ts) k)
        (InitialWrapHermite.coordinate (source ts) a s c i j)) :=
  Nat.card_congr (childGlobalNumericPairingEquiv ts k a s c i j)

/-- The actual initial term expectation is a count on the original proper
child slots and the unchanged root slots. -/
theorem integral_termProduct_child_global {n d m : ℕ}
    (ts : Fin (n + 2) → DerivationTree) (k : Fin 5) (a : Fin m)
    (s : Fin (source ts).squares ↪ Fin m)
    (c : Fin ((source ts).interior + 2) ↪ Fin d) (i j : Fin d) :
    (∫ v : Fin m → Fin d → ℝ,termProduct (source ts) k v a s c i j ∂gaussianSample d m) =
      (Nat.card (GlobalNumericPairing (degree ts k) (coordinate ts a s c i j)) : ℝ) *
        (d : ℝ)⁻¹ ^ ((∑ x : Factor ts, degree ts k x) / 2) := by
  simp_rw [termProduct_eq_child_array]
  exact integral_numeric_hermite_product_global _ _

/-- Copy indices and child colors are retained when several actual initial
collision terms occur in one moment. -/
def copiesFactorEmbedding {B : Type*} {n : B → ℕ}
    (ts : ∀ b : B, Fin (n b + 2) → DerivationTree) :
    (Σ b : B, Factor (ts b)) ↪ Σ b : B, InitialWrapHermite.Factor (source (ts b)) :=
  Function.Embedding.sigmaMap (Function.Embedding.refl B)
    (fun b => ⟨factorMap (ts b), factorMap_injective (ts b)⟩)

noncomputable def copiesSlotEquiv {B : Type*} {n : B → ℕ}
    (ts : ∀ b : B, Fin (n b + 2) → DerivationTree) (k : B → Fin 5) :
    GlobalSlots (fun x : Σ b : B, Factor (ts b) => degree (ts x.1) (k x.1) x.2) ≃
      GlobalSlots (fun x : Σ b : B, InitialWrapHermite.Factor (source (ts b)) =>
        InitialWrapHermite.degree (source (ts x.1)) (k x.1) x.2) :=
  (Equiv.sigmaAssoc (fun b (x : Factor (ts b)) => Fin (degree (ts b) (k b) x))).trans
    ((Equiv.sigmaCongrRight (fun b => activeSlotEquiv (ts b) (k b))).trans
      (Equiv.sigmaAssoc
        (fun b (x : InitialWrapHermite.Factor (source (ts b))) =>
          Fin (InitialWrapHermite.degree (source (ts b)) (k b) x))).symm)

theorem copiesSlotEquiv_color {B : Type*} {n : B → ℕ}
    (ts : ∀ b : B, Fin (n b + 2) → DerivationTree) (k : B → Fin 5)
    (x : GlobalSlots (fun x : Σ b : B, Factor (ts b) => degree (ts x.1) (k x.1) x.2)) :
    (copiesSlotEquiv ts k x).1 = copiesFactorEmbedding ts x.1 := rfl

theorem copiesSlotEquiv_color_eq_iff {B : Type*} {n : B → ℕ}
    (ts : ∀ b : B, Fin (n b + 2) → DerivationTree) (k : B → Fin 5)
    (x y : GlobalSlots (fun x : Σ b : B, Factor (ts b) => degree (ts x.1) (k x.1) x.2)) :
    (copiesSlotEquiv ts k x).1 = (copiesSlotEquiv ts k y).1 ↔ x.1 = y.1 :=
  (copiesFactorEmbedding ts).injective.eq_iff

noncomputable def copiesGlobalNumericPairingEquiv {B : Type*} {n : B → ℕ} {d m : ℕ}
    (ts : ∀ b : B, Fin (n b + 2) → DerivationTree) (k : B → Fin 5) (a : B → Fin m)
    (s : ∀ b, Fin (source (ts b)).squares ↪ Fin m)
    (c : ∀ b, Fin ((source (ts b)).interior + 2) ↪ Fin d) (i j : B → Fin d) :
    GlobalNumericPairing
      (fun x : Σ b : B, Factor (ts b) => degree (ts x.1) (k x.1) x.2)
      (fun x : Σ b : B, Factor (ts b) =>
        coordinate (ts x.1) (a x.1) (s x.1) (c x.1) (i x.1) (j x.1) x.2) ≃
    GlobalNumericPairing
      (fun x : Σ b : B, InitialWrapHermite.Factor (source (ts b)) =>
        InitialWrapHermite.degree (source (ts x.1)) (k x.1) x.2)
      (fun x : Σ b : B, InitialWrapHermite.Factor (source (ts b)) =>
        InitialWrapHermite.coordinate (source (ts x.1))
          (a x.1) (s x.1) (c x.1) (i x.1) (j x.1) x.2) :=
  globalPairingEquivOfSlots _ _ _ _ (copiesSlotEquiv ts k)
    (copiesSlotEquiv_color_eq_iff ts k)
    (fun x => activeSlotEquiv_coordinate (ts x.1.1) (k x.1.1)
      (a x.1.1) (s x.1.1) (c x.1.1) (i x.1.1) (j x.1.1) ⟨x.1.2,x.2⟩)

theorem copiesGlobalNumericPairing_card_eq {B : Type*} {n : B → ℕ} {d m : ℕ}
    (ts : ∀ b : B, Fin (n b + 2) → DerivationTree) (k : B → Fin 5) (a : B → Fin m)
    (s : ∀ b, Fin (source (ts b)).squares ↪ Fin m)
    (c : ∀ b, Fin ((source (ts b)).interior + 2) ↪ Fin d) (i j : B → Fin d) :
    Nat.card (GlobalNumericPairing
      (fun x : Σ b : B, Factor (ts b) => degree (ts x.1) (k x.1) x.2)
      (fun x : Σ b : B, Factor (ts b) =>
        coordinate (ts x.1) (a x.1) (s x.1) (c x.1) (i x.1) (j x.1) x.2)) =
    Nat.card (GlobalNumericPairing
      (fun x : Σ b : B, InitialWrapHermite.Factor (source (ts b)) =>
        InitialWrapHermite.degree (source (ts x.1)) (k x.1) x.2)
      (fun x : Σ b : B, InitialWrapHermite.Factor (source (ts b)) =>
        InitialWrapHermite.coordinate (source (ts x.1))
          (a x.1) (s x.1) (c x.1) (i x.1) (j x.1) x.2)) :=
  Nat.card_congr (copiesGlobalNumericPairingEquiv ts k a s c i j)

theorem integral_product_termProduct_child_global {B : Type*} [Fintype B]
    {n : B → ℕ} {d m : ℕ}
    (ts : ∀ b : B, Fin (n b + 2) → DerivationTree) (k : B → Fin 5) (a : B → Fin m)
    (s : ∀ b, Fin (source (ts b)).squares ↪ Fin m)
    (c : ∀ b, Fin ((source (ts b)).interior + 2) ↪ Fin d) (i j : B → Fin d) :
    (∫ v : Fin m → Fin d → ℝ,
      (∏ b : B,termProduct (source (ts b)) (k b) v (a b) (s b) (c b) (i b) (j b))
        ∂gaussianSample d m) =
    (Nat.card (GlobalNumericPairing
      (fun x : Σ b : B, Factor (ts b) => degree (ts x.1) (k x.1) x.2)
      (fun x : Σ b : B, Factor (ts b) =>
        coordinate (ts x.1) (a x.1) (s x.1) (c x.1) (i x.1) (j x.1) x.2)) : ℝ) *
      (d : ℝ)⁻¹ ^ ((∑ x : Σ b : B,Factor (ts b),degree (ts x.1) (k x.1) x.2) / 2) := by
  have hp (v : Fin m → Fin d → ℝ) :
      (∏ b : B,termProduct (source (ts b)) (k b) v (a b) (s b) (c b) (i b) (j b)) =
      ∏ x : Σ b : B,Factor (ts b),
        (sampleHermite d (degree (ts x.1) (k x.1) x.2)).eval
          (v (coordinate (ts x.1) (a x.1) (s x.1) (c x.1) (i x.1) (j x.1) x.2).1
            (coordinate (ts x.1) (a x.1) (s x.1) (c x.1) (i x.1) (j x.1) x.2).2) := by
    simp_rw [termProduct_eq_child_array]
    exact (Fintype.prod_sigma' (fun b (x : Factor (ts b)) =>
      (sampleHermite d (degree (ts b) (k b) x)).eval
        (v (coordinate (ts b) (a b) (s b) (c b) (i b) (j b) x).1
          (coordinate (ts b) (a b) (s b) (c b) (i b) (j b) x).2))).symm
  simp_rw [hp]
  exact integral_numeric_hermite_product_global _ _

end EllipsoidFitting.Graph.InitialWrapHermite.ChildTransport

end

/-! ## `wick_normalization` -/

section

/-! # Exact shared Gaussian normalization of all initial collision sectors

Original factors, including zero-degree factors, retain their colors in a
product of actual marked terms. The two inverse-dimension coefficients make
the five sectors have exactly the same power of the dimension.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialWrapHermite
open HorizontalSpaceSupport

def coefficientPower (k : Fin 5) : ℕ := if k = 2 ∨ k = 3 then 1 else 0

theorem coefficient_eq_inv_pow (d : ℕ) (k : Fin 5) :
    coefficient d k = (d : ℝ)⁻¹^(coefficientPower k) := by
  by_cases hk : k = 2 ∨ k = 3 <;> simp [coefficient,coefficientPower,hk,one_div]

abbrev ProductFactor {B : Type*} (τ : B → FramedShape) := Σ b : B,Factor (τ b)

def productDegree {B : Type*} (τ : B → FramedShape) (k : B → Fin 5) :
    ProductFactor τ → ℕ := fun x => degree (τ x.1) (k x.1) x.2

def productCoordinate {B : Type*} {d m : ℕ} (τ : B → FramedShape) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d) :
    ProductFactor τ → Fin m × Fin d :=
  fun x => coordinate (τ x.1) (a x.1) (s x.1) (c x.1) (i x.1) (j x.1) x.2

/-- A product of literal marked summands supplies its own global pairing
count on the original factor colors. Endpoints may already coincide. -/
theorem integral_product_termProduct_global {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B → FramedShape) (k : B → Fin 5) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d) :
    (∫ v : Fin m → Fin d → ℝ,
      (∏ b : B,termProduct (τ b) (k b) v (a b) (s b) (c b) (i b) (j b))
        ∂gaussianSample d m)=
      (Nat.card (GlobalNumericPairing (productDegree τ k)
        (productCoordinate τ a s c i j)) : ℝ)*
        (d : ℝ)⁻¹^((∑ x : ProductFactor τ,productDegree τ k x)/2) := by
  have hprod (v : Fin m → Fin d → ℝ) :
      (∏ b : B,termProduct (τ b) (k b) v (a b) (s b) (c b) (i b) (j b))=
      ∏ x : ProductFactor τ,
        (sampleHermite d (productDegree τ k x)).eval
          (v (productCoordinate τ a s c i j x).1 (productCoordinate τ a s c i j x).2) := by
    exact (Fintype.prod_sigma' (fun b (x : Factor (τ b)) =>
      (sampleHermite d (degree (τ b) (k b) x)).eval
        (v (coordinate (τ b) (a b) (s b) (c b) (i b) (j b) x).1
          (coordinate (τ b) (a b) (s b) (c b) (i b) (j b) x).2))).symm
  simp_rw [hprod]
  exact integral_numeric_hermite_product_global _ _

theorem product_total_degree_with_coefficient_of_rows {B : Type*} [Fintype B]
    (τ : B → FramedShape) (hτ : ∀ b,(τ b).DegreeFourRows) (k : B → Fin 5) :
    (∑ x : ProductFactor τ,productDegree τ k x)+2*(∑ b : B,coefficientPower (k b))=
      4*(∑ b : B,((τ b).squares+1)) := by
  classical
  change (∑ x : Σ b : B,Factor (τ b),degree (τ x.1) (k x.1) x.2)+_=_
  rw [Fintype.sum_sigma,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simpa only [coefficientPower,mul_ite,mul_one,mul_zero] using
    total_degree_with_coefficient_of_rows (τ b) (hτ b) (k b)

/-- Including the explicit sector coefficient gives one common Gaussian
power, exactly two per old or new row. No probabilistic bound is assumed. -/
theorem coefficient_product_integral_normalized_of_rows {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B → FramedShape) (hτ : ∀ b,(τ b).DegreeFourRows) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d) :
    (∏ b : B,coefficient d (k b))*
      (∫ v : Fin m → Fin d → ℝ,
        (∏ b : B,termProduct (τ b) (k b) v (a b) (s b) (c b) (i b) (j b))
          ∂gaussianSample d m)=
      (Nat.card (GlobalNumericPairing (productDegree τ k)
        (productCoordinate τ a s c i j)) : ℝ)*
        (d : ℝ)⁻¹^(2*(∑ b : B,((τ b).squares+1))) := by
  classical
  have he : (∑ x : ProductFactor τ,productDegree τ k x)/2+
      (∑ b : B,coefficientPower (k b))=2*(∑ b : B,((τ b).squares+1)) := by
    have ht := product_total_degree_with_coefficient_of_rows τ hτ k
    omega
  rw [integral_product_termProduct_global]
  simp_rw [coefficient_eq_inv_pow]
  rw [Finset.prod_pow_eq_pow_sum]
  calc
    _ = (Nat.card (GlobalNumericPairing (productDegree τ k)
        (productCoordinate τ a s c i j)) : ℝ)*
          (d : ℝ)⁻¹^((∑ x : ProductFactor τ,productDegree τ k x)/2+
            (∑ b : B,coefficientPower (k b))) := by rw [pow_add];ring
    _ = _ := by rw [he]

theorem product_total_degree_with_coefficient {B : Type*} [Fintype B]
    (τ : B → FramedShape) (hτ : ∀ b,ProperHorizontalShape (τ b)) (k : B → Fin 5) :
    (∑ x : ProductFactor τ,productDegree τ k x)+2*(∑ b : B,coefficientPower (k b))=
      4*(∑ b : B,((τ b).squares+1)) :=
  product_total_degree_with_coefficient_of_rows τ (fun b => degreeFourRows_of_horizontalShape (hτ b)) k

theorem coefficient_product_integral_normalized {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B → FramedShape) (hτ : ∀ b,ProperHorizontalShape (τ b)) (k : B → Fin 5)
    (a : B → Fin m) (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d) :
    (∏ b : B,coefficient d (k b))*
      (∫ v : Fin m → Fin d → ℝ,
        (∏ b : B,termProduct (τ b) (k b) v (a b) (s b) (c b) (i b) (j b))
          ∂gaussianSample d m)=
      (Nat.card (GlobalNumericPairing (productDegree τ k)
        (productCoordinate τ a s c i j)) : ℝ)*
        (d : ℝ)⁻¹^(2*(∑ b : B,((τ b).squares+1))) :=
  coefficient_product_integral_normalized_of_rows τ (fun b => degreeFourRows_of_horizontalShape (hτ b)) k a s c i j

/-- Positivity needed to release source-label exclusions holds for the
actual multi-copy terms, including all coordinate coincidences. -/
theorem integral_product_termProduct_nonneg {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B → FramedShape) (k : B → Fin 5) (a : B → Fin m)
    (s : ∀ b,Fin (τ b).squares ↪ Fin m)
    (c : ∀ b,Fin ((τ b).interior+2) ↪ Fin d) (i j : B → Fin d) :
    0 ≤ (∫ v : Fin m → Fin d → ℝ,
      (∏ b : B,termProduct (τ b) (k b) v (a b) (s b) (c b) (i b) (j b))
        ∂gaussianSample d m) := by
  rw [integral_product_termProduct_global]
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)

end EllipsoidFitting.Graph.InitialWrapHermite

end

/-! ## `entry_count` -/

section

/-! # Actual marked-entry moments as finite global Wick counts

This expands the implemented positive initial matrix, with its literal
injective source labelings, five sector choices, and nonzero entry condition.
No class loss, diagram count, or asymptotic estimate is an input.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialWrapHermite
open HorizontalSpaceSupport

abbrev InitialAssignment (τ : FramedShape) (d m : ℕ) :=
  Fin m × ((Fin τ.squares ↪ Fin m) × ((Fin (τ.interior+2) ↪ Fin d) × Fin 5))

def ValidAssignment {d m : ℕ} (τ : FramedShape) (x : InitialAssignment τ d m)
    (i j : Fin d) : Prop :=
  i ≠ j ∧ Marked τ x.2.2.2 x.1 x.2.1 x.2.2.1 i j

noncomputable def assignmentTerm {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (x : InitialAssignment τ d m) (i j : Fin d) : ℝ :=
  if ValidAssignment τ x i j then
    coefficient d x.2.2.2 * termProduct τ x.2.2.2 v x.1 x.2.1 x.2.2.1 i j else 0

theorem positiveInitialSum_eq_assignments {d m : ℕ} (τ : FramedShape)
    (v : Fin m → Fin d → ℝ) (i j : Fin d) :
    positiveInitialSum τ v i j=∑ x : InitialAssignment τ d m,assignmentTerm τ v x i j := by
  classical
  by_cases hij : i=j
  · simp [positiveInitialSum,assignmentTerm,ValidAssignment,hij]
  · simp [positiveInitialSum,InitialAssignment,Fintype.sum_prod_type,
      assignmentTerm,ValidAssignment,hij]

private theorem termProduct_isPolyFn {d m : ℕ} (τ : FramedShape) (k : Fin 5)
    (a : Fin m) (s : Fin τ.squares ↪ Fin m) (c : Fin (τ.interior+2) ↪ Fin d)
    (i j : Fin d) : IsPolyFn (fun v : Fin m → Fin d → ℝ => termProduct τ k v a s c i j) := by
  unfold termProduct
  apply IsPolyFn.prod
  intro x _
  simp_rw [Polynomial.eval_eq_sum_range]
  apply IsPolyFn.sum
  intro n _
  exact ((IsPolyFn.coord (coordinate τ a s c i j x).1
    (coordinate τ a s c i j x).2).pow n).smul _

/-- All finite sums and products in the literal marked expansion are
integrable under the actual Gaussian sample. -/
theorem positiveInitialSum_isPolyFn {d m : ℕ} (τ : FramedShape) (i j : Fin d) :
    IsPolyFn (fun v : Fin m → Fin d → ℝ => positiveInitialSum τ v i j) := by
  classical
  simp_rw [positiveInitialSum_eq_assignments]
  apply IsPolyFn.sum
  intro x _
  by_cases hx : ValidAssignment τ x i j
  · simp only [assignmentTerm,hx,ite_true]
    exact (termProduct_isPolyFn τ _ _ _ _ _ _).smul _
  · simpa only [assignmentTerm,hx,ite_false] using
      (IsPolyFn.const (d := d) (m := m) 0)

/-- The entrywise moment used by a trace cycle is an exact sum over literal
marked labelings and genuine global pairing counts, at the shared Gaussian
normalization. In particular root/source collisions remain in the count. -/
theorem integral_product_positiveInitialSum_eq_count {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B → FramedShape) (hτ : ∀ b,ProperHorizontalShape (τ b)) (i j : B → Fin d) :
    (∫ v : Fin m → Fin d → ℝ,(∏ b : B,positiveInitialSum (τ b) v (i b) (j b))
      ∂gaussianSample d m)=
      ∑ x : (∀ b,InitialAssignment (τ b) d m),
        if ∀ b,ValidAssignment (τ b) (x b) (i b) (j b) then
          (Nat.card (GlobalNumericPairing (productDegree τ (fun b => (x b).2.2.2))
            (productCoordinate τ (fun b => (x b).1) (fun b => (x b).2.1)
              (fun b => (x b).2.2.1) i j)) : ℝ)*
            (d : ℝ)⁻¹^(2*(∑ b : B,((τ b).squares+1))) else 0 := by
  classical
  have hp (v : Fin m → Fin d → ℝ) :
      (∏ b : B,positiveInitialSum (τ b) v (i b) (j b))=
      ∑ x : (∀ b,InitialAssignment (τ b) d m),
        if ∀ b,ValidAssignment (τ b) (x b) (i b) (j b) then
          (∏ b : B,coefficient d (x b).2.2.2)*
            (∏ b : B,termProduct (τ b) (x b).2.2.2 v
              (x b).1 (x b).2.1 (x b).2.2.1 (i b) (j b)) else 0 := by
    simp_rw [positiveInitialSum_eq_assignments]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [assignmentTerm,Fintype.prod_ite_zero,Finset.prod_mul_distrib]
  simp_rw [hp]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases hx : ∀ b,ValidAssignment (τ b) (x b) (i b) (j b)
    · simp only [ite_eq_left hx]
      rw [integral_const_mul]
      exact coefficient_product_integral_normalized τ hτ _ _ _ _ _ _
    · simp only [ite_eq_right hx,integral_zero]
  · intro x _
    by_cases hx : ∀ b,ValidAssignment (τ b) (x b) (i b) (j b)
    · simp only [ite_eq_left hx]
      exact ((IsPolyFn.prod Finset.univ (fun b _ =>
        termProduct_isPolyFn (τ b) _ _ _ _ _ _)).smul _).integrable
    · simp only [ite_eq_right hx]
      exact (IsPolyFn.const (d := d) (m := m) 0).integrable

theorem integral_product_positiveInitialSum_nonneg {B : Type*} [Fintype B] {d m : ℕ}
    (τ : B → FramedShape) (hτ : ∀ b,ProperHorizontalShape (τ b)) (i j : B → Fin d) :
    0 ≤ (∫ v : Fin m → Fin d → ℝ,(∏ b : B,positiveInitialSum (τ b) v (i b) (j b))
      ∂gaussianSample d m) := by
  rw [integral_product_positiveInitialSum_eq_count τ hτ]
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
  · exact le_rfl

end EllipsoidFitting.Graph.InitialWrapHermite

end
