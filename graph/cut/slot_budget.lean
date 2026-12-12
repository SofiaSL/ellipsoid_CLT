import graph.cut.partition
import graph.exceptional.zero

/-!
# Slot budget

This module collects the following parts, each in its own section:

- `component_ports`: Bounding actual cut-component starts by removed Fourier incidences
- `slot_budget`: Physical cut slots are charged to removed vertices
-/

/-! ## `component_ports` -/

section

/-!
# Bounding actual cut-component starts by removed Fourier incidences

Every neighbor of a removed vertex injects into an incident Fourier slot.
Encoded cactus vertices have at most four such slots. This gives an actual
component count for every vertex cut, with no reconstruction assumption.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.BipartiteShape

noncomputable def incidentSlotCount (τ : BipartiteShape) : τ.Vertex → ℕ
  | .inl a => ∑ c, τ.index a c
  | .inr c => ∑ a, τ.index a c

private theorem positive_card_le_sum {β : Type*} [Fintype β] (w : β → ℕ) :
    Fintype.card {x : β // w x ≠ 0} ≤ ∑ x, w x := by
  classical
  let f : {x : β // w x ≠ 0} → Σ x, Fin (w x) :=
    fun x => ⟨x.val, ⟨0, Nat.pos_of_ne_zero x.property⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (congrArg Sigma.fst hab)
  simpa only [Fintype.card_sigma, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

/-- The number of distinct adjacent vertices is at most the actual number
of Fourier slots, allowing repeated Hermite incidences. -/
theorem neighbor_card_le_incidentSlotCount (τ : BipartiteShape) (v : τ.Vertex) :
    Nat.card {x : τ.Vertex // τ.Adjacent v x} ≤ τ.incidentSlotCount v := by
  classical
  cases v with
  | inl a =>
    let e : {x : τ.Vertex // τ.Adjacent (.inl a) x} ≃
        {c : Fin τ.circles // τ.index a c ≠ 0} :=
      { toFun := fun x => by
          rcases x with ⟨x, hx⟩
          cases x with
          | inl b => exact False.elim hx
          | inr c => exact ⟨c, hx⟩
        invFun := fun c => ⟨.inr c.val, c.property⟩
        left_inv := by
          rintro ⟨x, hx⟩
          cases x with
          | inl b => exact False.elim hx
          | inr c => rfl
        right_inv := by intro c; rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    exact positive_card_le_sum _
  | inr c =>
    let e : {x : τ.Vertex // τ.Adjacent (.inr c) x} ≃
        {a : Fin τ.squares // τ.index a c ≠ 0} :=
      { toFun := fun x => by
          rcases x with ⟨x, hx⟩
          cases x with
          | inl a => exact ⟨a, hx⟩
          | inr b => exact False.elim hx
        invFun := fun a => ⟨.inl a.val, a.property⟩
        left_inv := by
          rintro ⟨x, hx⟩
          cases x with
          | inl a => rfl
          | inr b => exact False.elim hx
        right_inv := by intro a; rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    exact positive_card_le_sum _

/-- Each boundary incidence is counted by a Fourier slot at its removed
endpoint, even when its other endpoint was not retained. -/
theorem boundaryPort_card_le (τ : BipartiteShape) (D : Finset τ.Vertex) :
    Nat.card (TraceCut.BoundaryPort τ.Adjacent D) ≤
      ∑ d : {x : τ.Vertex // x ∈ D}, τ.incidentSlotCount d.val := by
  classical
  let N := Σ d : {x : τ.Vertex // x ∈ D}, {x : τ.Vertex // τ.Adjacent d.val x}
  let f : TraceCut.BoundaryPort τ.Adjacent D → N :=
    fun p => ⟨p.val.1, ⟨p.val.2.val, p.property⟩⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Sigma.fst hpq
    · apply Subtype.ext
      exact congrArg (fun z : N => z.2.val) hpq
  calc
    _ ≤ Nat.card N := Nat.card_le_card_of_injective f hf
    _ = ∑ d : {x : τ.Vertex // x ∈ D},
        Nat.card {x : τ.Vertex // τ.Adjacent d.val x} := by
      simp only [N, Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ ≤ _ := Finset.sum_le_sum (fun d _ => neighbor_card_le_incidentSlotCount τ d.val)

end EllipsoidFitting.Graph.BipartiteShape

namespace EllipsoidFitting.Graph.OriginalEstimatesProof

/-- Every actual encoded vertex has at most four incident Fourier slots. -/
theorem encoded_incidentSlotCount_le_four (t : Quantitative.DerivationTree)
    (v : (Cactus.encode t).toShape.Vertex) :
    (Cactus.encode t).toShape.incidentSlotCount v ≤ 4 := by
  cases v with
  | inl a =>
    change (∑ c, (Cactus.encode t).toShape.index a c) ≤ 4
    exact (Cactus.encode_row_sum t a).le
  | inr c =>
    exact (encoded_column_sum_le_two t c).trans (by omega)

/-- Removing `D` from an actual cactus leaves at most `1+4|D|` components.
For exceptional overlap vertices, the checked occurrence bound then controls
these starting points by the trace length and deficit. -/
theorem encoded_cut_component_card_le_removed (t : Quantitative.DerivationTree)
    (D : Finset (Cactus.encode t).toShape.Vertex) :
    Nat.card (TraceCut.Component (Cactus.encode t).toShape.Adjacent
      (fun _ _ h => h.symm) D) ≤ 1 + 4 * D.card := by
  have hcomp := encoded_cut_component_card_le t D
  have hports := BipartiteShape.boundaryPort_card_le (Cactus.encode t).toShape D
  have hsum : (∑ d : {x : (Cactus.encode t).toShape.Vertex // x ∈ D},
      (Cactus.encode t).toShape.incidentSlotCount d.val) ≤ 4 * D.card := by
    calc
      _ ≤ ∑ _d : {x : (Cactus.encode t).toShape.Vertex // x ∈ D}, 4 :=
        Finset.sum_le_sum (fun d _ => encoded_incidentSlotCount_le_four t d.val)
      _ = _ := by simp [mul_comm]
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof

end

/-! ## `slot_budget` -/

section

/-!
# Physical cut slots are charged to removed vertices

A slot incident to two removed endpoints may be charged twice by the upper
bound. Actual square degree four and circle degree at most two give at most
four removed slots per deleted vertex.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.SquareTree

open BipartiteShape OriginalEstimatesProof

theorem cutSlots_card_le_incidentSlotCount (t : SquareTree)
    (D : Finset t.encode.toShape.Vertex) :
    (t.cutSlots D).card ≤ ∑ v ∈ D, t.encode.toShape.incidentSlotCount v := by
  classical
  let τ := t.encode.toShape
  have hcard : (t.cutSlots D).card =
      ∑ b : Fin τ.squares, ∑ c : Fin τ.circles,
        if (.inl b : τ.Vertex) ∈ D ∨ (.inr c : τ.Vertex) ∈ D then τ.index b c else 0 := by
    rw [cutSlots, Finset.card_eq_sum_ones, Finset.sum_filter]
    simp only [FourierSlot, RowSlot, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    change (∑ _r : Fin (τ.index b c),
      if (.inl b : τ.Vertex) ∈ D ∨ (.inr c : τ.Vertex) ∈ D then 1 else 0) = _
    by_cases h : (.inl b : τ.Vertex) ∈ D ∨ (.inr c : τ.Vertex) ∈ D <;> simp [h]
  rw [hcard]
  have hlocal (b : Fin τ.squares) (c : Fin τ.circles) :
      (if (.inl b : τ.Vertex) ∈ D ∨ (.inr c : τ.Vertex) ∈ D then τ.index b c else 0) ≤
        (if (.inl b : τ.Vertex) ∈ D then τ.index b c else 0) +
          (if (.inr c : τ.Vertex) ∈ D then τ.index b c else 0) := by
    by_cases hs : (.inl b : τ.Vertex) ∈ D <;>
      by_cases hc : (.inr c : τ.Vertex) ∈ D <;> simp [hs, hc]
  calc
    _ ≤ ∑ b : Fin τ.squares, ∑ c : Fin τ.circles,
        ((if (.inl b : τ.Vertex) ∈ D then τ.index b c else 0) +
          (if (.inr c : τ.Vertex) ∈ D then τ.index b c else 0)) :=
      Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun c _ => hlocal b c))
    _ = (∑ b : Fin τ.squares,
        if (.inl b : τ.Vertex) ∈ D then ∑ c, τ.index b c else 0) +
        (∑ c : Fin τ.circles,
        if (.inr c : τ.Vertex) ∈ D then ∑ b, τ.index b c else 0) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun b c => if (.inr c : τ.Vertex) ∈ D then τ.index b c else 0)]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro x _ <;> split_ifs <;> simp
    _ = ∑ v : τ.Vertex, if v ∈ D then τ.incidentSlotCount v else 0 := by
      rw [Fintype.sum_sum_type]
      rfl
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rfl

theorem cutSlots_card_le_four_removed (t : SquareTree)
    (D : Finset t.encode.toShape.Vertex) : (t.cutSlots D).card ≤ 4 * D.card := by
  have hv (v : t.encode.toShape.Vertex) : t.encode.toShape.incidentSlotCount v ≤ 4 := by
    have h := encoded_incidentSlotCount_le_four t.compress
    rw [SquareTree.encode_compress] at h
    exact h v
  calc
    _ ≤ ∑ v ∈ D, t.encode.toShape.incidentSlotCount v := cutSlots_card_le_incidentSlotCount t D
    _ ≤ ∑ _v ∈ D, 4 := Finset.sum_le_sum (fun v _ => hv v)
    _ = _ := by simp [Nat.mul_comm]

end EllipsoidFitting.Graph.SquareTree

end
