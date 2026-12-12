import graph.vertical.initial.full.row_transport
import graph.pointed_label_gluing
import graph.vertical.initial.actual.seeded_cycle
import graph.vertical.initial.full.row_slot_coordinates
import graph.vertical.initial.joint.row_alphabet_budget

/-!
# Target tape count

This module collects the following parts, each in its own section:

- `known_row_class_closure`: Original known edges reconstruct both rows of their actual class
- `target_tape_count`: Concrete original target-slot pool and bounded tape count
-/

/-! ## `known_row_class_closure` -/

section

/-! # Original known edges reconstruct both rows of their actual class

A known cross mate identifies the partner physical row. The eight-slot
matching code then reconstructs the complete original class, including
the partner's physical component. Old-source colors supply the cross
condition without requiring the entering circle to be regular.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

theorem fullRowMateCode_determines_both_rows_from_cross_enter
    {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a bW bV : RowOccurrence τ)
    (hp : TwoPhysicalRowClass p a bW) (hq : TwoPhysicalRowClass q a bV)
    (enter : Fin 4)
    (he : W.val.val (fullRowSlot τ hshape a enter)=
      V.val.val (fullRowSlot τ hshape a enter))
    (hcross : factorRow τ (W.val.val (fullRowSlot τ hshape a enter)).1≠a)
    (hc : fullRowMateCode p W hshape a bW hp=fullRowMateCode q V hshape a bV hq) :
    bW=bV ∧ ∀ x : FullRowClassSlot,
      W.val.val (fullRowClassSlot τ hshape a bW x)=
        V.val.val (fullRowClassSlot τ hshape a bV x) := by
  have hb := (fullRowMateCode_determines_mates_from_cross_enter p q W V
    hshape a bW bV hp hq enter he hcross hc).1
  cases hb
  exact ⟨rfl,fullRowMateCode_determines_class_mates p q W V hshape a bW hp hq hc⟩

/-- An actual known old-source edge, including an edge over a removed
irregular circle, reconstructs the entire original eight-slot row class. -/
theorem fullRowMateCode_determines_both_rows_of_known_old_slot
    {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a : OldRow τ)
    (bW bV : RowOccurrence τ)
    (hp : TwoPhysicalRowClass p (Sum.inl a) bW)
    (hq : TwoPhysicalRowClass q (Sum.inl a) bV)
    (x : VerticalRootPairGramWick.SourceRowSlots (τ a.1) a.2)
    (he : W.val.val (sourceRowSlot τ (fun _ => 0) a.1 a.2 x)=
      V.val.val (sourceRowSlot τ (fun _ => 0) a.1 a.2 x))
    (hc : fullRowMateCode p W hshape (Sum.inl a) bW hp=
      fullRowMateCode q V hshape (Sum.inl a) bV hq) :
    bW=bV ∧ ∀ z : FullRowClassSlot,
      W.val.val (fullRowClassSlot τ hshape (Sum.inl a) bW z)=
        V.val.val (fullRowClassSlot τ hshape (Sum.inl a) bV z) := by
  let z := sourceRowSlot τ (fun _ => 0) a.1 a.2 x
  let n := (fullRowSlotCoordinates τ hshape z).2
  have hz : fullRowSlot τ hshape (Sum.inl a) n=z :=
    (fullRowSlot_of_row τ hshape z (Sum.inl a) rfl).symm
  apply fullRowMateCode_determines_both_rows_from_cross_enter p q W V hshape
    (Sum.inl a) bW bV hp hq n ?_ ?_ hc
  · simpa only [hz] using he
  · rw [hz]
    exact source_slot_mate_row_ne_self p (fun _ => 0) W a.1 a.2 x

/-- If the actual local code has no edge from this physical row to its
partner, its four original mates are already determined by local symbols.
The unused partner address is unnecessary in this case. -/
theorem fullRowMateCode_determines_internal_row_without_seed
    {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (a bW bV : RowOccurrence τ)
    (hp : TwoPhysicalRowClass p a bW) (hq : TwoPhysicalRowClass q a bV)
    (hc : fullRowMateCode p W hshape a bW hp=fullRowMateCode q V hshape a bV hq)
    (hlocal : ∀ s : Fin 4,((fullRowMateCode p W hshape a bW hp).val (0,s)).1=0) :
    ∀ s : Fin 4,W.val.val (fullRowSlot τ hshape a s)=
      V.val.val (fullRowSlot τ hshape a s) := by
  intro s
  have hW := fullRowMateCode_spec p W hshape a bW hp (0,s)
  have hV := fullRowMateCode_spec q V hshape a bV hq (0,s)
  rw [←hc] at hV
  have hu := hlocal s
  simp only [fullRowClassSlot,fullRowClassRow,hu,Fin.val_zero,ite_true] at hW hV
  exact hW.trans hV.symm

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `target_tape_count` -/

section

/-! # Concrete original target-slot pool and bounded tape count

The actual full-root target alphabet has four slots per original old/root
row. A per-copy row cap therefore supplies an explicit positive pool bound;
fixed-vector padding counts all shorter actual tapes with no length field.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

abbrev OriginalTargetTape {K : ℕ} (τ : Fin K → FramedShape) (L : ℕ) :=
  BoundedTargetTape.Tape (TraceCircleIndex τ×Bool) L

/-- Both equivalences are literal original-slot coordinate equivalences;
no whole wrapped-source injectivity is imposed. -/
theorem originalTargetPool_card {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) :
    Nat.card (TraceCircleIndex τ×Bool)=4*(∑ b : Fin K,((τ b).squares+1)) := by
  calc
    _ = Nat.card (FullSlots τ) := (Nat.card_congr (fullFlatPortEquiv τ hshape)).symm
    _ = Nat.card (RowOccurrence τ×Fin 4) := Nat.card_congr (fullRowSlotCoordinates τ hshape)
    _ = 4*(∑ b : Fin K,((τ b).squares+1)) := by
      rw [Nat.card_prod,Nat.card_fin,physical_row_count_eq_sum]
      exact Nat.mul_comm _ _

theorem originalTargetPool_card_le {K B : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hB : ∀ b,(τ b).squares+1≤ B) : Nat.card (TraceCircleIndex τ×Bool)≤4*K*B := by
  rw [originalTargetPool_card τ hshape]
  have hs : (∑ b : Fin K,((τ b).squares+1))≤ K*B := by
    calc
      _ ≤ ∑ _b : Fin K,B := Finset.sum_le_sum (fun b _ => hB b)
      _ = K*B := by simp
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 4 hs

/-- This form permits an empty original copy index and zero tape length. -/
theorem originalTargetTape_card_le {K B L : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hB : ∀ b,(τ b).squares+1≤ B) :
    Nat.card (OriginalTargetTape τ L)≤(4*K*B+1)^L :=
  (BoundedTargetTape.tape_card_le (TraceCircleIndex τ×Bool) L).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (originalTargetPool_card_le τ hshape hB) 1) L)

/-- The explicit original slot pool pays only exponential padding in q+r.
The actual address exponent is L, even if its tape is strictly shorter. -/
theorem originalTargetTape_card_le_trace_excess {K B L : ℕ}
    (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hK : 0< K) (hB : ∀ b,(τ b).squares+1≤ B)
    (q r : ℕ) (hL : L≤4*q+4*r) :
    Nat.card (OriginalTargetTape τ L)≤16^q*16^r*(4*K*B)^L := by
  have hBpos : 0< B := by have hh := hB ⟨0,hK⟩;omega
  have hU : 1≤4*K*B := Nat.mul_pos (Nat.mul_pos (by decide) hK) hBpos
  exact BoundedTargetTape.tape_card_le_trace_excess q r L (4*K*B) hU
    (originalTargetPool_card_le τ hshape hB) hL

theorem originalTargetTape_card_le_refunded_trace_excess {K B : ℕ}
    (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hK : 0< K) (hB : ∀ b,(τ b).squares+1≤ B) (q r : ℕ) :
    Nat.card (OriginalTargetTape τ (4*q+4*r-2))≤
      16^q*16^r*(4*K*B)^(4*q+4*r-2) :=
  originalTargetTape_card_le_trace_excess τ hshape hK hB q r (Nat.sub_le _ _)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
