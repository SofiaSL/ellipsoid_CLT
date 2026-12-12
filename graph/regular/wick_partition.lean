import graph.regular.component_partition
import graph.overlap.dimension_bound
import graph.outgoing

/-!
# Wick partition

This module collects the following parts, each in its own section:

- `contractions`: The exact Wick mass at a twice-appearing square class
- `pairing_equiv`: Actual regular-square Wick choices as all class-preserving slot bijections
- `wick_partition`: Partition recognition for every actual Wick slot transport
-/

/-! ## `contractions` -/

section

/-!
# The exact Wick mass at a twice-appearing square class

Only the two matched row incidences contribute to each coordinate of a
regular square class. Its complete contraction mass is therefore the product
of the source row's Hermite factorials. Encoded cactus rows have at most one
index-two incidence, so this exact mass is at most two. Exceptional circle
classes cause no extra factor at a regular square class.
-/

open MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators Classical NNReal ENNReal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance regularContractionsCircleFintype {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

private theorem contractions_cast_eq_moment_one {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : Quotient p.square) (C : Quotient p.circle) :
    (overlapCoordinateContractions p (s, C) : ℝ) = overlapCoordinateMoment 1 p s C := by
  simpa only [Nat.cast_one, inv_one, one_pow, mul_one] using
    (overlapCoordinateMoment_eq_contractions 1 p (s, C)).symm

/-- The exact coordinate contraction count of a regular square, including
coordinates whose index is zero. -/
theorem regularSquare_coordinate_contractions_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i ≠ j)
    (b : Fin (τ i).squares) (b' : Fin (τ j).squares)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (honly : ∀ t a, Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      t = i ∨ t = j)
    (c : Fin (τ i).circles) :
    overlapCoordinateContractions p
      (Quotient.mk p.square ⟨i, b⟩, Quotient.mk p.circle ⟨i, c⟩) =
        ((τ i).index b c).factorial := by
  classical
  have hmoment : overlapCoordinateMoment 1 p (Quotient.mk p.square ⟨i, b⟩)
      (Quotient.mk p.circle ⟨i, c⟩) = (((τ i).index b c).factorial : ℝ) := by
    by_cases hz : (τ i).index b c = 0
    · have hprod (x : ℝ) :
          (∏ t, ∏ a : Fin (τ t).squares, ∏ e : Fin (τ t).circles,
            if Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ ∧
              Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨i, c⟩
            then (sampleHermite 1 ((τ t).index a e)).eval x else 1) = 1 := by
        apply Finset.prod_eq_one
        intro t _
        apply Finset.prod_eq_one
        intro a _
        apply Finset.prod_eq_one
        intro e _
        split_ifs with he
        · have hzero : (τ t).index a e = 0 := by
            rcases honly t a he.1 with ht | ht
            · subst t
              have ha : a = b := p.square_injective i a b (Quotient.exact he.1)
              have hc : e = c := p.circle_injective i e c (Quotient.exact he.2)
              simpa only [ha, hc] using hz
            · subst t
              have ha : a = b' := p.square_injective j a b'
                (Quotient.exact (he.1.trans hs.symm))
              subst a
              exact (twoBlock_coordinate_index_eq d p hindex h i j hij b c b' e hs he.2
                (fun t a _ ha _ => honly t a ha)).symm.trans hz
          simp only [hzero, sampleHermite_zero, eval_one]
        · rfl
      unfold overlapCoordinateMoment
      simp_rw [hprod]
      simp [hz]
    · obtain ⟨c', hc, hidx⟩ := twoBlock_square_incidence_partner d p hindex h i j hij
        b b' hs honly c (Nat.pos_of_ne_zero hz)
      have hprod (x : ℝ) :
          (∏ t, ∏ a : Fin (τ t).squares, ∏ e : Fin (τ t).circles,
            if Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ ∧
              Quotient.mk p.circle ⟨t, e⟩ = Quotient.mk p.circle ⟨i, c⟩
            then (sampleHermite 1 ((τ t).index a e)).eval x else 1) =
          (sampleHermite 1 ((τ i).index b c)).eval x *
            (sampleHermite 1 ((τ i).index b c)).eval x := by
        rw [Finset.prod_eq_mul_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij]
        · rw [coordinateBlockProduct_eq 1 p i b c _ _ rfl rfl,
            coordinateBlockProduct_eq 1 p j b' c' _ _ hs hc, ← hidx]
        · intro t _ hti
          apply Finset.prod_eq_one
          intro a _
          have hne : Quotient.mk p.square ⟨t, a⟩ ≠ Quotient.mk p.square ⟨i, b⟩ := by
            intro ha
            exact (honly t a ha).elim hti.1 hti.2
          exact Finset.prod_eq_one (fun _ _ => by simp [hne])
      unfold overlapCoordinateMoment
      simp_rw [hprod]
      simpa only [ite_true, Nat.cast_one, one_div_one, one_pow, mul_one] using sampleHermite_orthogonal 1
        (⟨(τ i).index b c, by have := hindex i b c; omega⟩ : Fin 3)
        (⟨(τ i).index b c, by have := hindex i b c; omega⟩ : Fin 3)
  have hc := contractions_cast_eq_moment_one p
    (Quotient.mk p.square ⟨i, b⟩) (Quotient.mk p.circle ⟨i, c⟩)
  rw [hmoment] at hc
  exact_mod_cast hc

/-- Circle classes not incident to the source block have no Wick choices in
a regular square row; their zero-degree coordinate contributes one. -/
theorem regularSquare_coordinate_contractions_outside {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i ≠ j)
    (b : Fin (τ i).squares) (b' : Fin (τ j).squares)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (honly : ∀ t a, Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      t = i ∨ t = j)
    (C : Quotient p.circle)
    (hout : C ∉ Set.range (fun c : Fin (τ i).circles => Quotient.mk p.circle ⟨i, c⟩)) :
    overlapCoordinateContractions p (Quotient.mk p.square ⟨i, b⟩, C) = 1 := by
  have hreverse : ∀ t a, Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨j, b'⟩ →
      t = j ∨ t = i := by
    intro t a ha
    exact (honly t a (ha.trans hs)).symm
  have hprod (x : ℝ) :
      (∏ t, ∏ a : Fin (τ t).squares, ∏ e : Fin (τ t).circles,
        if Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ ∧
          Quotient.mk p.circle ⟨t, e⟩ = C
        then (sampleHermite 1 ((τ t).index a e)).eval x else 1) = 1 := by
    apply Finset.prod_eq_one
    intro t _
    apply Finset.prod_eq_one
    intro a _
    apply Finset.prod_eq_one
    intro e _
    split_ifs with he
    · rcases honly t a he.1 with ht | ht
      · subst t
        exact False.elim (hout ⟨e, he.2⟩)
      · subst t
        have ha : a = b' := p.square_injective j a b'
          (Quotient.exact (he.1.trans hs.symm))
        subst a
        have hzero : (τ j).index b' e = 0 :=
          twoBlock_square_missing_circle_zero d p hindex h j i hij.symm b' b hs.symm
            hreverse e (fun c hc => hout ⟨c, hc.trans he.2⟩)
        simp only [hzero, sampleHermite_zero, eval_one]
    · rfl
  have hmoment : overlapCoordinateMoment 1 p (Quotient.mk p.square ⟨i, b⟩) C = 1 := by
    unfold overlapCoordinateMoment
    simp_rw [hprod]
    simp
  have hc := contractions_cast_eq_moment_one p (Quotient.mk p.square ⟨i, b⟩) C
  rw [hmoment] at hc
  exact_mod_cast hc

/-- All Wick choices at an actual regular square are exactly the intrinsic
source-row factorial product. This counts the noncanonical index-two slot
permutations as well. -/
theorem regularSquare_contraction_product_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (d : ℕ) (p : TraceOverlapPattern τ) (hindex : ∀ t b c, (τ t).index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i ≠ j)
    (b : Fin (τ i).squares) (b' : Fin (τ j).squares)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (honly : ∀ t a, Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      t = i ∨ t = j) :
    (∏ C : Quotient p.circle,
      overlapCoordinateContractions p (Quotient.mk p.square ⟨i, b⟩, C)) =
        ∏ c : Fin (τ i).circles, ((τ i).index b c).factorial := by
  symm
  apply Fintype.prod_of_injective
    (fun c : Fin (τ i).circles => Quotient.mk p.circle ⟨i, c⟩)
  · intro a c hac
    exact p.circle_injective i a c (Quotient.exact hac)
  · intro C hC
    exact regularSquare_coordinate_contractions_outside d p hindex h i j hij b b' hs honly C hC
  · intro c
    exact (regularSquare_coordinate_contractions_eq d p hindex h i j hij b b' hs honly c).symm

end EllipsoidFitting.Graph.OriginalEstimatesProof

namespace EllipsoidFitting.Graph.Cactus

open Quantitative BipartiteShape

/-- The row factorial product is two precisely at a repeated outgoing pair,
and one otherwise. Parent incidences contribute only factorial one. -/
theorem row_factorial_product_eq (t : DerivationTree) (b : Fin (encode t).toShape.squares) :
    (∏ c : Fin (encode t).toShape.circles, ((encode t).toShape.index b c).factorial) =
      if (outgoingAssignment t b).first = (outgoingAssignment t b).second then 2 else 1 := by
  let p := outgoingAssignment t b
  have hother (c : Fin (encode t).toShape.circles) (hc : c ≠ p.first) :
      ((encode t).toShape.index b c).factorial = 1 := by
    have hle := encode_index_le_two t b c
    have hne : (encode t).toShape.index b c ≠ 2 := by
      intro htwo
      exact hc ((p.index_two_iff (encode_parentPairs t b) c).mp htwo).2
    have hz : (encode t).toShape.index b c = 0 ∨ (encode t).toShape.index b c = 1 := by omega
    rcases hz with hz | hz <;> simp [hz]
  calc
    _ = ((encode t).toShape.index b p.first).factorial := by
      apply Finset.prod_eq_single p.first
      · intro c _ hc
        exact hother c hc
      · intro hn
        exact (hn (Finset.mem_univ _)).elim
    _ = _ := by rw [p.first_index]; split_ifs <;> norm_num

end EllipsoidFitting.Graph.Cactus

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

noncomputable local instance regularContractionsFinalCircleFintype {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

/-- Complete actual regular-square contraction mass is at most two on encoded
cacti. Circle classes may still be exceptional. -/
theorem encoded_regularSquare_contraction_product_le_two {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (Cactus.encode (ts i)).toShape))
    (h : overlapMoment d p ≠ 0) (i j : Fin k) (hij : i ≠ j)
    (b : Fin (Cactus.encode (ts i)).toShape.squares)
    (b' : Fin (Cactus.encode (ts j)).toShape.squares)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (hpair : appearanceBlocks p.square Sigma.fst (Quotient.mk p.square ⟨i, b⟩) = {i, j}) :
    (∏ C : Quotient p.circle,
      overlapCoordinateContractions p (Quotient.mk p.square ⟨i, b⟩, C)) ≤ 2 := by
  rw [regularSquare_contraction_product_eq d p (fun t => Cactus.encode_index_le_two (ts t))
    h i j hij b b' hs (square_class_exclusive_of_appearance_pair p i j b hpair),
    Cactus.row_factorial_product_eq]
  split_ifs <;> omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `pairing_equiv` -/

section

/-!
# Actual regular-square Wick choices as all class-preserving slot bijections

The correspondence retains every permutation of equal Hermite slots. It does
not impose the ordinal convention used to choose one canonical star map.
Two-factor Wick involutions are precisely bijections between the two fibers;
these fiber bijections assemble into all full row-slot equivalences preserving
quotient circle classes.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.Wick

/-- A pairing depends only on the equality relation of the factor colors. -/
def recolorEquiv {α ι κ : Type*} (c : α → ι) (d : α → κ)
    (h : ∀ x y, c x = c y ↔ d x = d y) : Pairing c ≃ Pairing d where
  toFun p := ⟨p.val, p.property.1, fun x hx => p.property.2 x ((h _ _).mpr hx)⟩
  invFun p := ⟨p.val, p.property.1, fun x hx => p.property.2 x ((h _ _).mp hx)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private noncomputable def fiberSwap {α ι : Type*} (color : α → ι) (a b : ι)
    (hcover : ∀ x, color x = a ∨ color x = b)
    (e : {x // color x = a} ≃ {x // color x = b}) (x : α) : α :=
  if hx : color x = a then (e ⟨x, hx⟩).val
  else (e.symm ⟨x, (hcover x).resolve_left hx⟩).val

private theorem fiberSwap_involutive {α ι : Type*} (color : α → ι) (a b : ι)
    (hab : a ≠ b) (hcover : ∀ x, color x = a ∨ color x = b)
    (e : {x // color x = a} ≃ {x // color x = b}) :
    Function.Involutive (fiberSwap color a b hcover e) := by
  intro x
  by_cases hx : color x = a
  · have hy : color (e ⟨x, hx⟩).val = b := (e ⟨x, hx⟩).property
    have hya : color (e ⟨x, hx⟩).val ≠ a := fun he => hab (he.symm.trans hy)
    simp [fiberSwap, hx, hya]
  · have hxb : color x = b := (hcover x).resolve_left hx
    have hy : color (e.symm ⟨x, hxb⟩).val = a := (e.symm ⟨x, hxb⟩).property
    have hswap : fiberSwap color a b hcover e x = (e.symm ⟨x, hxb⟩).val := by
      simp only [fiberSwap, dite_eq_right hx]
    rw [hswap]
    simp only [fiberSwap, dite_eq_left hy]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hxb⟩)

private noncomputable def pairingOfFiberEquiv {α ι : Type*}
    (color : α → ι) (a b : ι) (hab : a ≠ b)
    (hcover : ∀ x, color x = a ∨ color x = b)
    (e : {x // color x = a} ≃ {x // color x = b}) : Pairing color := by
  let f := fiberSwap color a b hcover e
  have hf : Function.Involutive f := fiberSwap_involutive color a b hab hcover e
  refine ⟨⟨f, f, hf, hf⟩, hf, ?_⟩
  intro x
  change color (fiberSwap color a b hcover e x) ≠ color x
  by_cases hx : color x = a
  · have hy : color (e ⟨x, hx⟩).val = b := (e ⟨x, hx⟩).property
    have hswap : fiberSwap color a b hcover e x = (e ⟨x, hx⟩).val := by
      simp only [fiberSwap, dite_eq_left hx]
    rw [hswap, hy, hx]
    exact hab.symm
  · have hxb : color x = b := (hcover x).resolve_left hx
    have hy : color (e.symm ⟨x, hxb⟩).val = a := (e.symm ⟨x, hxb⟩).property
    have hswap : fiberSwap color a b hcover e x = (e.symm ⟨x, hxb⟩).val := by
      simp only [fiberSwap, dite_eq_right hx]
    rw [hswap, hy, hxb]
    exact hab

private def fiberEquivOfPairing {α ι : Type*}
    (color : α → ι) (a b : ι)
    (hcover : ∀ x, color x = a ∨ color x = b) (p : Pairing color) :
    {x // color x = a} ≃ {x // color x = b} where
  toFun x := ⟨p.val x, (hcover (p.val x)).resolve_left
    (fun hx => p.property.2 x (hx.trans x.property.symm))⟩
  invFun x := ⟨p.val x, (hcover (p.val x)).resolve_right
    (fun hx => p.property.2 x (hx.trans x.property.symm))⟩
  left_inv x := Subtype.ext (p.property.1 x)
  right_inv x := Subtype.ext (p.property.1 x)

/-- An involution supported on two different factor colors is exactly an
arbitrary bijection of their slot fibers. Empty fibers are included. -/
noncomputable def twoFiberPairingEquiv {α ι : Type*}
    (color : α → ι) (a b : ι) (hab : a ≠ b)
    (hcover : ∀ x, color x = a ∨ color x = b) :
    Pairing color ≃ ({x // color x = a} ≃ {x // color x = b}) where
  toFun := fiberEquivOfPairing color a b hcover
  invFun := pairingOfFiberEquiv color a b hab hcover
  left_inv p := by
    apply Pairing.ext
    intro x
    change fiberSwap color a b hcover (fiberEquivOfPairing color a b hcover p) x = p.val x
    unfold fiberSwap
    split_ifs <;> rfl
  right_inv e := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change fiberSwap color a b hcover e x.val = (e x).val
    simp only [fiberSwap, dite_eq_left x.property]

end EllipsoidFitting.Graph.Wick

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- All full slot bijections with the same actual circle class at each image.
There is deliberately no slot-ordinal condition. -/
abbrev ClassPreservingEquiv {A B C : Type*} (a : A → C) (b : B → C) :=
  {e : A ≃ B // ∀ x, b (e x) = a x}

private def assembleFiberEquiv {A B C : Type*} (a : A → C) (b : B → C)
    (E : ∀ c, {x // a x = c} ≃ {x // b x = c}) : ClassPreservingEquiv a b := by
  let e := (Equiv.sigmaFiberEquiv a).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv b))
  refine ⟨e, ?_⟩
  intro x
  exact (E (a x) ⟨x, rfl⟩).property

private def restrictFiberEquiv {A B C : Type*} (a : A → C) (b : B → C)
    (e : ClassPreservingEquiv a b) (c : C) : {x // a x = c} ≃ {x // b x = c} :=
  e.val.subtypeEquiv (fun x => by rw [e.property x])

/-- Independent arbitrary coordinate-slot bijections are exactly all full
slot bijections preserving the coordinate label. -/
def fiberwiseEquiv {A B C : Type*} (a : A → C) (b : B → C) :
    (∀ c, {x // a x = c} ≃ {x // b x = c}) ≃ ClassPreservingEquiv a b where
  toFun := assembleFiberEquiv a b
  invFun := restrictFiberEquiv a b
  left_inv E := by
    funext c
    apply Equiv.ext
    rintro ⟨x, hx⟩
    cases hx
    rfl
  right_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl

abbrev CoordinateSlots {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : Quotient p.square) (C : Quotient p.circle) :=
  Σ a : OverlapIncidence τ, Fin (overlapCoordinateDegree p (s, C) a)

abbrev CoordinateBlockFiber {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : Quotient p.square) (C : Quotient p.circle) (i : Fin k) :=
  {a : CoordinateSlots p s C // a.1.1 = i}

abbrev RowCircleFiber {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (b : Fin (τ i).squares) (C : Quotient p.circle) :=
  {a : (τ i).RowSlot b // Quotient.mk p.circle ⟨i, a.1⟩ = C}

private theorem coordinateSlot_classes {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : Quotient p.square) (C : Quotient p.circle)
    (a : CoordinateSlots p s C) :
    Quotient.mk p.square ⟨a.1.1, a.1.2.1⟩ = s ∧
      Quotient.mk p.circle ⟨a.1.1, a.1.2.2⟩ = C := by
  have hpos : 0 < overlapCoordinateDegree p (s, C) a.1 := by have hh := a.2.isLt; omega
  unfold overlapCoordinateDegree at hpos
  split_ifs at hpos with he
  · exact Prod.mk.inj he
  · omega

private theorem coordinateSlot_factor_eq_iff_block_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (s : Quotient p.square) (C : Quotient p.circle)
    (a b : CoordinateSlots p s C) : a.1 = b.1 ↔ a.1.1 = b.1.1 := by
  constructor
  · exact congrArg Sigma.fst
  · intro heq
    have ha := coordinateSlot_classes p s C a
    have hb := coordinateSlot_classes p s C b
    rcases a with ⟨⟨i, ⟨u, c⟩⟩, r⟩
    rcases b with ⟨⟨j, ⟨v, e⟩⟩, q⟩
    change i = j at heq
    subst j
    have huv : u = v := p.square_injective i u v (Quotient.exact (ha.1.trans hb.1.symm))
    have hce : c = e := p.circle_injective i c e (Quotient.exact (ha.2.trans hb.2.symm))
    subst v
    subst e
    rfl

private def rowCircleIntoCoordinate {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (b : Fin (τ i).squares) (C : Quotient p.circle) :
    RowCircleFiber p i b C → CoordinateBlockFiber p (Quotient.mk p.square ⟨i, b⟩) C i :=
  fun a => ⟨⟨⟨i, b, a.val.1⟩, ⟨a.val.2.val, by
    simp [overlapCoordinateDegree, overlapCoordinateOf, a.property]⟩⟩, rfl⟩

private theorem rowCircleIntoCoordinate_bijective {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (b : Fin (τ i).squares) (C : Quotient p.circle) :
    Function.Bijective (rowCircleIntoCoordinate p i b C) := by
  constructor
  · intro a c hac
    have hfstVal : a.val.1.val = c.val.1.val := congrArg
      (fun x : CoordinateBlockFiber p (Quotient.mk p.square ⟨i, b⟩) C i => x.val.1.2.2.val) hac
    have hfst : a.val.1 = c.val.1 := Fin.ext hfstVal
    have hord : a.val.2.val = c.val.2.val := congrArg
      (fun x : CoordinateBlockFiber p (Quotient.mk p.square ⟨i, b⟩) C i => x.val.2.val) hac
    apply Subtype.ext
    rcases a with ⟨⟨a, u⟩, ha⟩
    rcases c with ⟨⟨c, v⟩, hc⟩
    change a = c at hfst
    subst c
    exact congrArg (fun z => (⟨a, z⟩ : (τ i).RowSlot b)) (Fin.ext hord)
  · intro a
    have hclass := coordinateSlot_classes p (Quotient.mk p.square ⟨i, b⟩) C a.val
    rcases a with ⟨⟨⟨t, ⟨b', c⟩⟩, r⟩, ht⟩
    change t = i at ht
    subst t
    have hb : b' = b := p.square_injective i b' b (Quotient.exact hclass.1)
    subst b'
    have hdegree : overlapCoordinateDegree p
        (Quotient.mk p.square ⟨i, b⟩, C) ⟨i, b, c⟩ = (τ i).index b c := by
      simp [overlapCoordinateDegree, overlapCoordinateOf, hclass.2]
    let a' : RowCircleFiber p i b C :=
      ⟨⟨c, ⟨r.val, by rw [← hdegree]; exact r.isLt⟩⟩, hclass.2⟩
    refine ⟨a', ?_⟩
    apply Subtype.ext
    apply Sigma.ext rfl
    exact heq_of_eq (Fin.ext rfl)

/-- The slots of one actual coordinate in one block are precisely its
Fourier row slots having that quotient circle class. -/
noncomputable def rowCircleCoordinateEquiv {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (b : Fin (τ i).squares) (C : Quotient p.circle) :
    RowCircleFiber p i b C ≃ CoordinateBlockFiber p (Quotient.mk p.square ⟨i, b⟩) C i :=
  Equiv.ofBijective (rowCircleIntoCoordinate p i b C)
    (rowCircleIntoCoordinate_bijective p i b C)

/-- All actual coordinate Wick involutions at a regular square are arbitrary
bijections of the corresponding source and target Fourier-slot fibers. -/
noncomputable def regularCoordinatePairingEquiv {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k) (hij : i ≠ j)
    (b : Fin (τ i).squares) (b' : Fin (τ j).squares)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (honly : ∀ t a, Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      t = i ∨ t = j) (C : Quotient p.circle) :
    Wick.Pairing (fun a : CoordinateSlots p (Quotient.mk p.square ⟨i, b⟩) C => a.1) ≃
      (RowCircleFiber p i b C ≃ RowCircleFiber p j b' C) := by
  let s := Quotient.mk p.square ⟨i, b⟩
  let block : CoordinateSlots p s C → Fin k := fun a => a.1.1
  have hcover (a : CoordinateSlots p s C) : block a = i ∨ block a = j :=
    honly _ _ (coordinateSlot_classes p s C a).1
  let E := Wick.recolorEquiv (fun a : CoordinateSlots p s C => a.1) block
    (coordinateSlot_factor_eq_iff_block_eq p s C)
  let I := Wick.twoFiberPairingEquiv block i j hij hcover
  let L := rowCircleCoordinateEquiv p i b C
  let R : RowCircleFiber p j b' C ≃ CoordinateBlockFiber p s C j := by
    simpa only [hs] using rowCircleCoordinateEquiv p j b' C
  exact E.trans (I.trans (Equiv.equivCongr L.symm R.symm))

/-- The complete family of actual coordinate Wick choices at one regular
square, including all empty and index-two coordinates. -/
abbrev RegularSquareWickChoices {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i : Fin k) (b : Fin (τ i).squares) :=
  ∀ C : Quotient p.circle,
    Wick.Pairing (fun a : CoordinateSlots p (Quotient.mk p.square ⟨i, b⟩) C => a.1)

/-- Complete actual Wick choices parametrize all row-slot bijections preserving
quotient circle classes, with no canonical ordinal restriction. The result
is purely combinatorial and includes zero-dimensional coordinate fibers. -/
noncomputable def regularSquareWickEquiv {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k) (hij : i ≠ j)
    (b : Fin (τ i).squares) (b' : Fin (τ j).squares)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (honly : ∀ t a, Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      t = i ∨ t = j) :
    RegularSquareWickChoices p i b ≃
      ClassPreservingEquiv
        (fun a : (τ i).RowSlot b => Quotient.mk p.circle ⟨i, a.1⟩)
        (fun a : (τ j).RowSlot b' => Quotient.mk p.circle ⟨j, a.1⟩) :=
  (Equiv.piCongrRight (regularCoordinatePairingEquiv p i j hij b b' hs honly)).trans
    (fiberwiseEquiv _ _)

noncomputable local instance regularPairingCircleFintype {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) : Fintype (Quotient p.circle) := Fintype.ofFinite _

/-- The exact number of all compatible full row-slot transports is the full
actual product of coordinate Wick contraction counts. -/
theorem regularSquareClassPreserving_card_eq {k : ℕ} {τ : Fin k → BipartiteShape}
    (p : TraceOverlapPattern τ) (i j : Fin k) (hij : i ≠ j)
    (b : Fin (τ i).squares) (b' : Fin (τ j).squares)
    (hs : Quotient.mk p.square ⟨j, b'⟩ = Quotient.mk p.square ⟨i, b⟩)
    (honly : ∀ t a, Quotient.mk p.square ⟨t, a⟩ = Quotient.mk p.square ⟨i, b⟩ →
      t = i ∨ t = j) :
    Nat.card (ClassPreservingEquiv
      (fun a : (τ i).RowSlot b => Quotient.mk p.circle ⟨i, a.1⟩)
      (fun a : (τ j).RowSlot b' => Quotient.mk p.circle ⟨j, a.1⟩)) =
        ∏ C : Quotient p.circle,
          overlapCoordinateContractions p (Quotient.mk p.square ⟨i, b⟩, C) := by
  rw [← Nat.card_congr (regularSquareWickEquiv p i j hij b b' hs honly)]
  rw [RegularSquareWickChoices, Nat.card_pi]
  rfl

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `wick_partition` -/

section

/-!
# Partition recognition for every actual Wick slot transport

All class-preserving full slot bijections have the same retained circle
images by within-block injectivity. Therefore the actual owned-route proof
applies to every Wick transport, including every permutation of repeated
Hermite slots. These orientations and Wick choices are counted jointly.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

open BipartiteShape

/-- Arbitrary class-preserving slot maps have the actual component circle
image at each retained endpoint; no slot-ordinal convention is required. -/
theorem RegularComponentMatching.classPreserving_circle {k : ℕ}
    {τ : Fin k → BipartiteShape} (p : TraceOverlapPattern τ) (i j : Fin k)
    (root : TraceCut.Retained (regularDeleted p i))
    (e : RegularComponentMatching p i root j)
    (a : {a : Fin (τ i).squares // (.inl a : (τ i).Vertex) ∉ componentDeleted p i root})
    (f : ClassPreservingEquiv
      (fun s : (τ i).RowSlot a.val => Quotient.mk p.circle ⟨i, s.1⟩)
      (fun s : (τ j).RowSlot (e.map.square a) => Quotient.mk p.circle ⟨j, s.1⟩))
    (s : (τ i).RowSlot a.val)
    (hs : (.inr s.1 : (τ i).Vertex) ∉ componentDeleted p i root) :
    (f.val s).1 = e.map.circle ⟨s.1, hs⟩ := by
  apply p.circle_injective j
  exact Quotient.exact ((f.property s).trans (e.circle_class ⟨s.1, hs⟩).symm)

/-- Every actual class-preserving full slot bijection preserves the unordered
row partition at a physically uncut owner root. This includes all repeated
slot permutations, rather than one canonical ordinal-preserving map. -/
theorem RegularComponentMatching.classPreserving_partition_preserved {k : ℕ}
    (ts : Fin k → SquareTree)
    (p : TraceOverlapPattern (fun i => (ts i).encode.toShape)) (i j : Fin k)
    (root : TraceCut.Retained (regularDeleted p i))
    (e : RegularComponentMatching p i root j)
    (a : {a : Fin (ts i).encode.toShape.squares //
      (.inl a : (ts i).encode.toShape.Vertex) ∉ componentDeleted p i root})
    (hclean : a.val ∉ (ts i).cutOwnerRoots ((ts i).cutSlots (regularDeleted p i)))
    (f : ClassPreservingEquiv
      (fun s : (ts i).encode.toShape.RowSlot a.val => Quotient.mk p.circle ⟨i, s.1⟩)
      (fun s : (ts j).encode.toShape.RowSlot (e.map.square a) => Quotient.mk p.circle ⟨j, s.1⟩)) :
    ∀ s q,
      ((ts j).encode.toShape.ExteriorVertex (e.map.square a) (.inr (f.val s).1) ↔
        (ts j).encode.toShape.ExteriorVertex (e.map.square a) (.inr (f.val q).1)) ↔
      ((ts i).encode.toShape.ExteriorVertex a.val (.inr s.1) ↔
        (ts i).encode.toShape.ExteriorVertex a.val (.inr q.1)) := by
  classical
  have hconstant (s q : (ts i).encode.toShape.RowSlot a.val)
      (hs : ¬(ts i).encode.toShape.ExteriorVertex a.val (.inr s.1))
      (hq : ¬(ts i).encode.toShape.ExteriorVertex a.val (.inr q.1)) :
      (ts j).encode.toShape.ExteriorVertex (e.map.square a) (.inr (f.val s).1) ↔
        (ts j).encode.toShape.ExteriorVertex (e.map.square a) (.inr (f.val q).1) := by
    have hso := ((ts i).rowSlotOwner_eq_self_iff a.val s).mpr hs
    have hqo := ((ts i).rowSlotOwner_eq_self_iff a.val q).mpr hq
    let R := ((ts i).ownedShape a.val).AvoidStep (.inl a.val)
    have hdomain (y : (ts i).encode.toShape.Vertex) (hy : Relation.ReflTransGen R (.inr s.1) y) :
        y ∉ componentDeleted p i root :=
      (not_mem_componentDeleted_iff p i root y).mpr
        (owned_route_in_regular_component ts p i root a hclean s hso hy)
    have hroute := (ts i).own_slots_reachAvoid_ownedShape a.val s q hso hqo
    have hmap := e.map.reachAvoid_map_of_domain a R
      (fun _ _ hstep => ⟨hstep.1, hstep.2.1,
        SquareTree.owned_adjacent_original (ts i) a.val hstep.2.2⟩)
      (.inr s.1) hdomain hroute
    have hsc := hdomain (.inr s.1) .refl
    have hqc := hdomain (.inr q.1) hroute
    rw [RegularComponentMatching.classPreserving_circle p i j root e a f s hsc,
      RegularComponentMatching.classPreserving_circle p i j root e a f q hqc]
    exact ⟨fun hx => hx.append hmap, fun hy => hy.append hmap.symm⟩
  have hp := preserves_pairs_of_one_side_constant f.val
    (fun s => ¬(ts i).encode.toShape.ExteriorVertex a.val (.inr s.1))
    (fun z => (ts j).encode.toShape.ExteriorVertex (e.map.square a) (.inr z.1))
    (by convert (SquareTree.encode_rowSlot_partition (ts i) a.val).2 using 1; congr!)
    (by convert (SquareTree.encode_rowSlot_partition (ts j) (e.map.square a)).1 using 1)
    (by convert (SquareTree.encode_rowSlot_partition (ts j) (e.map.square a)).2 using 1) hconstant
  intro s q
  simpa only [not_iff_not] using hp s q

/-- In particular every actual Wick choice gives a partition-preserving full
slot transport at an untouched regular owner root. There is one family of
slot choices here, so a second independent Wick factor is unnecessary. -/
theorem RegularComponentMatching.wick_partition_preserved {k : ℕ}
    (ts : Fin k → SquareTree) (d : ℕ)
    (p : TraceOverlapPattern (fun i => (ts i).encode.toShape))
    (hindex : ∀ t b c, (ts t).encode.toShape.index b c ≤ 2)
    (h : overlapMoment d p ≠ 0) (i j : Fin k)
    (root : TraceCut.Retained (regularDeleted p i))
    (e : RegularComponentMatching p i root j)
    (a : {a : Fin (ts i).encode.toShape.squares //
      (.inl a : (ts i).encode.toShape.Vertex) ∉ componentDeleted p i root})
    (hclean : a.val ∉ (ts i).cutOwnerRoots ((ts i).cutSlots (regularDeleted p i)))
    (w : RegularSquareWickChoices p i a.val) :
    let f := regularSquareWickEquiv p i j e.partner_ne a.val (e.map.square a)
      (e.square_class a)
      (square_class_exclusive_of_appearance_pair p i j a.val
        (component_appearance_pair d p hindex h i j root e.appearance_pair (.inl a.val) a.property)) w
    ∀ s q,
      ((ts j).encode.toShape.ExteriorVertex (e.map.square a) (.inr (f.val s).1) ↔
        (ts j).encode.toShape.ExteriorVertex (e.map.square a) (.inr (f.val q).1)) ↔
      ((ts i).encode.toShape.ExteriorVertex a.val (.inr s.1) ↔
        (ts i).encode.toShape.ExteriorVertex a.val (.inr q.1)) := by
  exact RegularComponentMatching.classPreserving_partition_preserved ts p i j root e a hclean _

end EllipsoidFitting.Graph.OriginalEstimatesProof

end
