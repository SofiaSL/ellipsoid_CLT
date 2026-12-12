import roadmap.critical_first_four_pair_columns
import roadmap.critical_first_sparse_copy_peeling

/-! # Column gluing when Wick pairs may stay within a copy

A column that meets two of the four paired groups must export from every
copy that contains it. Each group it meets therefore contains the column
in both copies. The minimum column budget leaves exactly three identifications
between the four local restrictions, all forced by the trace seams.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Roadmap.ShortCollision
open Quantitative EllipsoidFitting.Graph OriginalEstimatesProof CorePhysical ActualMixedCollision HorizontalJoin ProfileEscape
open private rows_of_no_shared disjoint_exports from roadmap.critical_first_sparse_copy_peeling
open private external_of_mates from roadmap.critical_first_confined_rows
open private group_onto from roadmap.critical_first_four_pair_columns

private abbrev Pos := Fin (2*4*(0+2))
variable {f : DerivationTree →₀ ℝ} (w : Pos → f.support)
private abbrev ts := fun i => (w i).val
private abbrev T := Shapes (ts w)
variable (p : TraceOverlapPattern (T w)) (hp : p ∈ minimumNativePatterns (q:=4) (n:=0) _)
variable (l : FirstFourPairLayout) (W : OverlapWickWitness p)
private abbrev C := CircleOccurrence (T w)
private abbrev Slot := FourierSlotOccurrence (T w)
private abbrev Paired := ∀ a : Slot w, copyOf (W.mate a).1.1 ≠ copyOf a.1.1 →
  copyOf (W.mate a).1.1 = firstOtherPairedCopy l (copyOf a.1.1)
private noncomputable abbrev groups (x : Quotient p.circle) :=
  Finset.univ.filter fun j => x ∈ firstPairColumnClasses p.circle (firstFourPairGroup l) j
private noncomputable abbrev copies (x : Quotient p.circle) := classCopies p.circle (fun a => copyOf a.1) x

include hp in
private theorem export_of_outside_column (a : Slot w) (b : C w)
    (same : p.circle.r b (slotCircle (ts w) a)) (outside : copyOf b.1 ≠ copyOf a.1.1) :
    copyOf (W.mate a).1.1 ≠ copyOf a.1.1 := by
  by_cases hs : (firstExternalSharedClasses p.square (copyOf a.1.1)).Nonempty
  · intro hi
    have hx := external_of_mates p.circle (a:=slotCircle (ts w) a) (b:=slotCircle (ts w) (W.mate a))
      rfl hi (W.mate_block_ne a) (Quotient.exact (W.mate_circle_class a)) outside same
    have h := first_shared_interface_weight w p hp (copyOf a.1.1)
    have hr := Finset.card_pos.mpr hs
    have hc := Finset.card_pos.mpr ⟨_,hx⟩
    change 0 < (firstExternalSharedClasses p.circle (copyOf a.1.1)).card at hc
    omega
  · exact disjoint_exports w p W (rows_of_no_shared w p hp hs) a rfl

private theorem paired_of_group_eq {e v : Fin 8} (hg : (l.symm e).1 = (l.symm v).1) (ne : e ≠ v) :
    firstOtherPairedCopy l e = v := by
  apply l.symm.injective
  simp only [firstOtherPairedCopy,Equiv.symm_apply_apply]
  apply Prod.ext
  · exact hg
  change (!(l.symm e).2) = (l.symm v).2
  have different := fun (h : (l.symm e).2 = (l.symm v).2) => ne (l.symm.injective (Prod.ext hg h))
  cases h₁ : (l.symm e).2 <;> cases h₂ : (l.symm v).2 <;> simp_all

private theorem copy_mem_groups {x : Quotient p.circle} {e : Fin 8} (h : e ∈ copies w p x) :
    (l.symm e).1 ∈ groups w p l x := by
  simp only [copies,classCopies,Finset.mem_filter,Finset.mem_univ,true_and] at h
  obtain ⟨a,ha,he⟩ := h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    a,ha,congrArg (fun v => (l.symm v).1) he⟩⟩

include hp in
private theorem multigroup_copies (paired : Paired w p l W) {x : Quotient p.circle}
    (multi : 1 < (groups w p l x).card) (e : Fin 8) (hg : (l.symm e).1 ∈ groups w p l x) :
    e ∈ copies w p x := by
  obtain ⟨a,ha,hg'⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).2).2
  simp only [copies,classCopies,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases he : copyOf a.1 = e
  · exact ⟨a,ha,he⟩
  obtain ⟨j,hj,jne⟩ := Finset.exists_mem_ne multi ((l.symm e).1)
  obtain ⟨b,hb,hj'⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2
  obtain ⟨s,hs⟩ := Cactus.encode_circle_not_isolated (w a.1).val a.2
  let z : Slot w := ⟨⟨a.1,s,a.2⟩,⟨0,Nat.pos_of_ne_zero hs⟩⟩
  have out : copyOf b.1 ≠ copyOf a.1 := fun h =>
    jne (hj'.symm.trans ((congrArg (fun v => (l.symm v).1) h).trans hg'))
  have exp := export_of_outside_column w p hp W z b (Quotient.exact (hb.trans ha.symm)) out
  exact ⟨slotCircle (ts w) (W.mate z),(W.mate_circle_class z).trans ha,(paired z exp).trans (paired_of_group_eq l hg' he)⟩

include hp in
/-- The four local column counts exceed the global count by exactly three,
including layouts with internal Wick mates. -/
theorem first_mixed_four_pair_column_excess (paired : Paired w p l W) :
    (∑ j, (firstPairColumnClasses p.circle (firstFourPairGroup l) j).card) =
      Fintype.card (Quotient p.circle) + 3 := by
  let G := groups w p l
  let S := copies w p
  have hg (x : Quotient p.circle) : (S x).card - 2 + 2 = 2*(G x).card := by
    let D := ((G x) ×ˢ (Finset.univ : Finset Bool)).map l.toEmbedding
    have hm (e : Fin 8) : e ∈ D ↔ (l.symm e).1 ∈ G x := by
      simp [D,Finset.mem_map_equiv]
    have sub : S x ⊆ D := fun e h => (hm e).mpr (copy_mem_groups w p l h)
    have size : D.card = 2*(G x).card := by simp [D,Nat.mul_comm]
    by_cases multi : 1 < (G x).card
    · have eqn := Finset.Subset.antisymm sub (fun e h => multigroup_copies w p hp l W paired multi e ((hm e).mp h))
      rw [eqn,size]
      omega
    · have hpos : 0 < (G x).card := by
        obtain ⟨a,rfl⟩ := Quotient.exists_rep x
        exact Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,rfl,rfl⟩⟩⟩
      have := Finset.card_le_card sub
      omega
  have he := (first_minimum_copy_budget w p hp).2.1
  change ∑ x, ((S x).card - 2) = 6 at he
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => hg x)
  rw [Finset.sum_add_distrib,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum] at hs
  have swap : (∑ x, (G x).card) = ∑ j, (firstPairColumnClasses p.circle (firstFourPairGroup l) j).card := by
    simp only [G,groups,Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [←Finset.card_filter]
    simp
  rw [swap,Nat.cast_id] at hs
  omega

include hp in
/-- Pair-local column relations and the cyclic trace seams generate the
entire column relation of a minimum pattern with this mixed layout. -/
theorem first_mixed_four_pair_column_gluing (paired : Paired w p l W) :
    firstPairTraceClosure p.circle (firstFourPairGroup l) = p.circle := by
  apply first_four_pair_refinement_eq p _ _ (group_onto l)
  · apply Setoid.eqvGen_le
    rintro a b (⟨_,h⟩ | ⟨i,rfl,rfl⟩)
    · exact h
    · exact p.trace_boundary i
  · exact fun a b hg h => Relation.EqvGen.rel a b (Or.inl ⟨hg,h⟩)
  · exact fun i => Relation.EqvGen.rel _ _ (Or.inr ⟨i,rfl,rfl⟩)
  · exact (first_mixed_four_pair_column_excess w p hp l W paired).le

end EllipsoidFitting.Roadmap.ShortCollision
