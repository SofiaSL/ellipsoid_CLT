import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Algebra.Ring.Periodic
import graph.root.pair_coordinate_sum
import Mathlib.Logic.Equiv.Fin.Basic
import graph.quartic.row_cycle

/-!
# Slot circle cycle recovery

This module collects the following parts, each in its own section:

- `regular_nonbacktracking_sequence`: Nonbacktracking sequences in a two-regular graph
- `coordinate_embedding_sum`: The exact original two-coordinate injection sum
- `slot_circle_cycle_recovery`: A true two-slot circle cycle has one address per continuation cell
-/

/-! ## `regular_nonbacktracking_sequence` -/

section

/-! # Nonbacktracking sequences in a two-regular graph

Two adjacent initial vertices determine the entire sequence. A return of
that ordered adjacent pair is exactly a period. Isolated graph vertices
are allowed by IsCycles, since every sequence here carries actual edges.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

variable {V : Type*} {G : SimpleGraph V}

/-- The actual unique other neighbor is the whole induction step. -/
theorem twoRegular_nonbacktracking_sequence_eq (hcyc : G.IsCycles)
    (f g : ℕ→ V) (hf : ∀t,G.Adj (f t) (f (t+1)))
    (hg : ∀t,G.Adj (g t) (g (t+1)))
    (hfn : ∀t,f (t+2)≠f t) (hgn : ∀t,g (t+2)≠g t)
    (h0 : f 0=g 0) (h1 : f 1=g 1) : ∀t,f t=g t := by
  have hp : ∀t,f t=g t ∧ f (t+1)=g (t+1) := by
    intro t
    induction t with
    | zero => exact ⟨h0,h1⟩
    | succ t ih =>
      obtain ⟨v,_,hu⟩ := hcyc.existsUnique_ne_adj (hf t).symm
      have hfv : f (t+2)=v := hu _ ⟨(hfn t).symm,hf (t+1)⟩
      have hgv : g (t+2)=v := by
        apply hu
        rw [ih.1,ih.2]
        exact ⟨(hgn t).symm,hg (t+1)⟩
      exact ⟨ih.2,hfv.trans hgv.symm⟩
  exact fun t => (hp t).1

theorem twoRegular_nonbacktracking_periodic_iff (hcyc : G.IsCycles)
    (f : ℕ→ V) (hf : ∀t,G.Adj (f t) (f (t+1)))
    (hfn : ∀t,f (t+2)≠f t) (L : ℕ) :
    Function.Periodic f L ↔ f L=f 0 ∧ f (L+1)=f 1 := by
  constructor
  · intro h
    exact ⟨by simpa only [Nat.zero_add] using h 0,
      by simpa only [Nat.add_comm 1 L] using h 1⟩
  · rintro ⟨h0,h1⟩
    have he := twoRegular_nonbacktracking_sequence_eq hcyc (fun t => f (t+L)) f
      (fun t => by simpa only [Nat.add_assoc,Nat.add_comm L 1] using hf (t+L)) hf
      (fun t => by simpa only [Nat.add_assoc,Nat.add_comm L 2] using hfn (t+L)) hfn
      (by simpa only [Nat.zero_add] using h0)
      (by simpa only [Nat.add_comm 1 L] using h1)
    exact he

/-- Every successful ordered-pair return propagates at every later time. -/
theorem twoRegular_nonbacktracking_add_eq_of_pair_return (hcyc : G.IsCycles)
    (f : ℕ→ V) (hf : ∀t,G.Adj (f t) (f (t+1)))
    (hfn : ∀t,f (t+2)≠f t) (L : ℕ)
    (h0 : f L=f 0) (h1 : f (L+1)=f 1) (t : ℕ) : f (t+L)=f t :=
  (twoRegular_nonbacktracking_periodic_iff hcyc f hf hfn L).mpr ⟨h0,h1⟩ t

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `coordinate_embedding_sum` -/

section

/-! # The exact original two-coordinate injection sum

A Fin2 embedding is precisely an ordered pair of distinct coordinates.
This converts the original higher-Hermite extension sum to its signed
sample-norm formula, including empty coordinate domains.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.PairLinearization
variable {α : Type*}

noncomputable def twoCoordinateEmbeddingEquiv :
    (Fin 2 ↪ α) ≃ {p : α × α // p.1 ≠ p.2} where
  toFun e := ⟨(e 0,e 1),fun h => by
    have hh := e.injective h
    have hv := congrArg Fin.val hh
    norm_num at hv⟩
  invFun p := ⟨fun u => if u=0 then p.val.1 else p.val.2,by
    intro u v h
    fin_cases u <;> fin_cases v
    · rfl
    · exact False.elim (p.property (by simpa using h))
    · exact False.elim (p.property (by simpa using h.symm))
    · rfl⟩
  left_inv e := by
    apply Function.Embedding.ext
    intro u
    fin_cases u <;> rfl
  right_inv p := by
    apply Subtype.ext
    rfl

 theorem sum_twoCoordinateEmbeddings [Fintype α] (F : α → α → ℝ) :
    (∑ e : Fin 2 ↪ α, F (e 0) (e 1)) =
      ∑ a : α, ∑ b : α, if a=b then 0 else F a b := by
  classical
  calc
    _ = ∑ p : {p : α×α // p.1 ≠ p.2}, F p.val.1 p.val.2 := by
      apply Fintype.sum_equiv twoCoordinateEmbeddingEquiv
      intro e
      rfl
    _ = ∑ p ∈ Finset.univ.filter (fun p : α×α => p.1 ≠ p.2), F p.1 p.2 := by
      exact (Finset.sum_subtype (Finset.univ.filter (fun p : α×α => p.1 ≠ p.2))
        (by intro p; simp only [Finset.mem_filter,Finset.mem_univ,true_and]) (fun p => F p.1 p.2)).symm
    _ = _ := by
      rw [Finset.sum_filter,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : a=b <;> simp [h]

 theorem sum_twoCoordinateEmbeddings_pairRemainder [Fintype α] (d : ℕ) (x : α → ℝ) :
    (∑ e : Fin 2 ↪ α, pairRemainder d (x (e 0)) (x (e 1))) =
      (∑ a : α, x a^2)^2-(∑ a : α, x a^4)-
        (Fintype.card α : ℝ)*((Fintype.card α : ℝ)-1)/(d : ℝ)^2 := by
  rw [sum_twoCoordinateEmbeddings (fun a b => pairRemainder d (x a) (x b))]
  have he : (∑ a : α, ∑ b : α, if a=b then 0 else pairRemainder d (x a) (x b)) =
      ∑ a ∈ (Finset.univ : Finset α),
        ∑ b ∈ (Finset.univ : Finset α).erase a, pairRemainder d (x a) (x b) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero,zero_add]
    congr 1
    ext b
    simp [eq_comm]
  rw [he,sum_distinct_pairRemainder]
  simp only [Finset.card_univ]

end EllipsoidFitting.Graph.PairLinearization

end

/-! ## `slot_circle_cycle_recovery` -/

section

/-! # A true two-slot circle cycle has one address per continuation cell

Duplicating each original port gives a quartic row with a dummy angular
flip. Actual mates preserve the duplicate coordinate, as do all cycle
splices. Therefore the dummy bits and final bit are identically zero.
One entering original mate and m-2 further original circle ports recover
the whole true m-circle class. The m=2 base needs no further data.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.TwoSlotCycle
open MatchingFiber FiniteIncidence
variable {R : Type*} [Fintype R]

abbrev Port (R : Type*) := R×Fin 2
abbrev Pairing (R : Type*) := Wick.Pairing (id : Port R→ Port R)
abbrev circleSetoid (P : Pairing R) : Setoid R:=imageSetoid P Prod.fst

omit [Fintype R] in
noncomputable def lift (P : Pairing R) : QuarticCycle.Pairing R:=by
  refine ⟨Equiv.prodCongr P.val (Equiv.refl (Fin 2)),?_,?_⟩
  · rintro ⟨a,u⟩
    exact Prod.ext (P.property.1 a) rfl
  · intro z h
    exact P.property.2 z.1 (congrArg Prod.fst h)

 omit [Fintype R] in
 theorem lift_apply (P : Pairing R) (z : QuarticCycle.Slot R) :
    (lift P).val z=(P.val z.1,z.2):=rfl

 omit [Fintype R] in
 theorem lift_commutes (P : Pairing R) (z : QuarticCycle.Slot R) :
    (lift P).val (QuarticCycle.flip z)=QuarticCycle.flip ((lift P).val z):=rfl

 omit [Fintype R] in
 theorem lift_no_common (P : Pairing R) (z : QuarticCycle.Slot R) :
    (lift P).val z≠QuarticCycle.flip z:=by
  intro h
  have hh : z.2=z.2.rev:=congrArg Prod.snd h
  have hn (u : Fin 2) : u≠u.rev:=by fin_cases u <;> decide
  exact hn z.2 hh

 omit [Fintype R] in
 theorem lift_row_setoid (P : Pairing R) : QuarticCycle.rowSetoid (lift P)=circleSetoid P:=by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge z=>exact Relation.EqvGen.rel _ _ (EdgeStep.edge z.1)
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge z=>exact Relation.EqvGen.rel _ _ (EdgeStep.edge (z,0))

omit [Fintype R] in
private theorem conjugate_preserves_duplicate (Q : QuarticCycle.Pairing R)
    (hp : ∀z,(Q.val z).2=z.2) (a b : R×Fin 2) (z : QuarticCycle.Slot R) :
    ((QuarticCycle.conjugate Q a b).val z).2=z.2:=by
  rw [QuarticCycle.conjugate_apply]
  exact hp (QuarticCycle.angleSwap a b z)

omit [Fintype R] in
private theorem remainder_preserves_duplicate (n : ℕ) (Q : QuarticCycle.Pairing R)
    (hp : ∀z,(Q.val z).2=z.2) (r : R) (z : QuarticCycle.Slot R) :
    ((QuarticCycle.remainder n Q r).val z).2=z.2:=by
  induction n generalizing Q with
  | zero=>exact hp z
  | succ n ih=>
    exact ih _ (conjugate_preserves_duplicate Q hp _ _) 

omit [Fintype R] in
private theorem targets_duplicate_zero (n : ℕ) (Q : QuarticCycle.Pairing R)
    (hp : ∀z,(Q.val z).2=z.2) (r : R) (z : QuarticCycle.Slot R)
    (hz : z∈QuarticCycle.targets n Q r) : z.2=0:=by
  induction n generalizing Q with
  | zero=>exact False.elim (List.not_mem_nil hz)
  | succ n ih=>
    change z∈Q.val ((r,0),0)::QuarticCycle.targets n
      (QuarticCycle.conjugate Q (r,0) ((Q.val ((r,0),0)).1.1,(Q.val ((r,0),0)).1.2.rev)) r at hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hp _
    · exact ih _ (conjugate_preserves_duplicate Q hp _ _) hz

 omit [Fintype R] in
 theorem lastBit_lift_zero (n : ℕ) (P : Pairing R) (r : R) :
    QuarticCycle.lastBit n (lift P) r=0:=
  remainder_preserves_duplicate n (lift P) (fun _=>rfl) r ((r,0),0)

omit [Fintype R] in
private theorem list_restore (L : List (QuarticCycle.Slot R))
    (hL : ∀z∈L,z.2=0) : L=(L.map Prod.fst).map (fun a=>(a,0)):=by
  rw [List.map_map]
  calc
    L=L.map id:=(List.map_id L).symm
    _=L.map (fun a=>(a.1,0)):=by
      apply List.map_congr_left
      intro a ha
      exact Prod.ext rfl (hL a ha)

noncomputable def enteredTargets (n : ℕ) (P : Pairing R) (r : R) : List (Port R):=
  ((QuarticCycle.targets (n+1) (lift P) r).tail).map Prod.fst

 omit [Fintype R] in
 theorem enteredTargets_length (n : ℕ) (P : Pairing R) (r : R) :
    (enteredTargets n P r).length=n:=by
  simp only [enteredTargets,List.length_map,QuarticCycle.entered_cycle_address_length]

 theorem entered_circle_record_ext (n : ℕ) (P G : Pairing R) (r : R)
    (hP : (quotientPhysicalSupport (circleSetoid P) (Quotient.mk _ r)).card=n+2)
    (hG : (quotientPhysicalSupport (circleSetoid G) (Quotient.mk _ r)).card=n+2)
    (hentry : P.val (r,0)=G.val (r,0))
    (hcode : enteredTargets n P r=enteredTargets n G r)
    (z : Port R) (hz : (circleSetoid P).r z.1 r) : P.val z=G.val z:=by
  have hPc : (quotientPhysicalSupport (QuarticCycle.rowSetoid (lift P)) (Quotient.mk _ r)).card=n+2:=by
    rw [lift_row_setoid]
    exact hP
  have hGc : (quotientPhysicalSupport (QuarticCycle.rowSetoid (lift G)) (Quotient.mk _ r)).card=n+2:=by
    rw [lift_row_setoid]
    exact hG
  have he : (lift P).val ((r,0),0)=(lift G).val ((r,0),0):=Prod.ext hentry rfl
  have ht : (QuarticCycle.targets (n+1) (lift P) r).tail=
      (QuarticCycle.targets (n+1) (lift G) r).tail:=by
    calc
      _=(enteredTargets n P r).map (fun a=>(a,0)):=
        list_restore _ (fun a ha=>targets_duplicate_zero (n+1) (lift P) (fun _=>rfl) r a
          (List.mem_of_mem_tail ha))
      _=(enteredTargets n G r).map (fun a=>(a,0)):=congrArg (fun L : List (Port R)=>L.map (fun a=>(a,0))) hcode
      _=_:=(list_restore _ (fun a ha=>targets_duplicate_zero (n+1) (lift G) (fun _=>rfl) r a
        (List.mem_of_mem_tail ha))).symm
  have hb : QuarticCycle.lastBit (n+1) (lift P) r=QuarticCycle.lastBit (n+1) (lift G) r:=
    (lastBit_lift_zero _ _ _).trans (lastBit_lift_zero _ _ _).symm
  have hz' : (QuarticCycle.rowSetoid (lift P)).r (QuarticCycle.row (z,0)) r:=by
    rw [lift_row_setoid]
    exact hz
  have hh:=QuarticCycle.entered_cycle_record_ext n (lift P) (lift G) r hPc hGc
    (lift_commutes P) (lift_commutes G) (lift_no_common P) (lift_no_common G) he ht hb (z,0) hz'
  exact congrArg Prod.fst hh

end TwoSlotCycle
end EllipsoidFitting.Graph.MatchingEdges

end
