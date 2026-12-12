import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic
import graph.vertical.initial.rooted.trace_directions
import graph.vertical.initial.root.skeleton_sample
import graph.vertical.initial.physical
import graph.vertical.initial.exceptional_circle_support

/-!
# Forced trace seed

This module collects the following parts, each in its own section:

- `optional_target_prefix`: A presence mask decodes an optional target prefix and its suffix
- `repeated_internal_middle`: Internal copies with external outer root mates have positive middle mass
- `forced_trace_seed`: Regular trace circles supply their actual mate for free
-/

/-! ## `optional_target_prefix` -/

section

/-! # A presence mask decodes an optional target prefix and its suffix

Only present targets enter the tape. The finite Boolean mask determines
which positions consume a target, so neither a prefix length nor a suffix
length is stored. The round trip preserves an arbitrary later target tape.
-/

open scoped BigOperators
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.OptionalTargetPrefix
variable {A : Type*}

def writeOptionalPrefix : List (Option A)→ List A
  | [] => []
  | none::xs => writeOptionalPrefix xs
  | some a::xs => a::writeOptionalPrefix xs

def readOptionalPrefix : List Bool→ List A→ Option (List (Option A)×List A)
  | [],tape => some ([],tape)
  | false::mask,tape => do
      let rest ← readOptionalPrefix mask tape
      pure (none::rest.1,rest.2)
  | true::_mask,[] => none
  | true::mask,a::tape => do
      let rest ← readOptionalPrefix mask tape
      pure (some a::rest.1,rest.2)

/-- The reader sees the presence mask and joined stream only. -/
theorem readOptionalPrefix_write (xs : List (Option A)) (suffix : List A) :
    readOptionalPrefix (xs.map Option.isSome) (writeOptionalPrefix xs++suffix)=some (xs,suffix) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [writeOptionalPrefix,readOptionalPrefix,ih]

/-- Equal masks and one equal joined stream recover both the complete
optional vector and the untouched suffix, with no length side channel. -/
theorem joined_prefix_injective (xs ys : List (Option A)) (suffix tail : List A)
    (hm : xs.map Option.isSome=ys.map Option.isSome)
    (ht : writeOptionalPrefix xs++suffix=writeOptionalPrefix ys++tail) :
    xs=ys ∧ suffix=tail := by
  have hx := readOptionalPrefix_write xs suffix
  have hy := readOptionalPrefix_write ys tail
  rw [hm,ht] at hx
  have he : (xs,suffix)=(ys,tail) := Option.some.inj (hx.symm.trans hy)
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem writeOptionalPrefix_length (xs : List (Option A)) :
    (writeOptionalPrefix xs).length=(xs.map (fun x => if x.isSome then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [writeOptionalPrefix,ih,Nat.add_comm]

/-- Canonical finite order writes exactly the genuinely present entries. -/
theorem writeOptionalPrefix_ofFn_length {K : ℕ} (f : Fin K→ Option A) :
    (writeOptionalPrefix (List.ofFn f)).length=
      (Finset.univ.filter (fun b => (f b).isSome)).card := by
  rw [writeOptionalPrefix_length]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def]
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

/-- The canonical vector version recovers actual functions, not just the
length of their encodings. -/
theorem joined_vector_injective {K : ℕ} (f g : Fin K→ Option A) (suffix tail : List A)
    (hm : ∀ b,(f b).isSome=(g b).isSome)
    (ht : writeOptionalPrefix (List.ofFn f)++suffix=
      writeOptionalPrefix (List.ofFn g)++tail) : f=g ∧ suffix=tail := by
  have hmask : (List.ofFn f).map Option.isSome=(List.ofFn g).map Option.isSome := by
    rw [List.map_ofFn,List.map_ofFn]
    apply congrArg List.ofFn
    funext b
    exact hm b
  have h := joined_prefix_injective (List.ofFn f) (List.ofFn g) suffix tail hmask ht
  exact ⟨List.ofFn_injective h.1,h.2⟩

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.OptionalTargetPrefix

end

/-! ## `repeated_internal_middle` -/

section

/-! # Internal copies with external outer root mates have positive middle mass -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick
open InitialWrapHermite InitialWrapSurvival

/-- Either chronological direction of the root meets the opposite trace
endpoint. This argument uses actual outer root mates and requires no cactus
separator or row-repetition estimate. -/
theorem weightedMiddle_pos_of_external_outer_root_ports
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (r0 : Fin (extraDegree (k b) 0)) (r1 : Fin (extraDegree (k b) 1))
    (hin : (W.val.val (rootSlot τ k b 0 r0)).1.1 ≠ b)
    (hout : (W.val.val (rootSlot τ k b 1 r1)).1.1 ≠ b)
    (hb0 : 0 < b.val) (hb1 : b.val+1 < K) : 1 ≤ weightedMiddle p b := by
  by_contra h
  have hz : weightedMiddle p b=0 := by omega
  have hrows : middleRowClasses p b=∅ := by
    apply Finset.card_eq_zero.mp
    unfold weightedMiddle at hz
    omega
  have hroot : Quotient.mk p.square (Sum.inr b)∈squareAt p b := by
    exact Finset.mem_insert_self _ _
  rcases rowClass_first_or_last_of_no_middle p b hrows _ hroot with hf | hl
  · have hpositive := incoming_external_root_first_gives_middle p k W b r0 hb0 hin hf
    omega
  · have hpositive := outgoing_external_root_last_gives_middle p k W b r1 hb1 hout hl
    omega


/-- In the four-unit-factor sectors, absence of source/outer collisions
forces both endpoint factors to contract outside this copy. -/
theorem weightedMiddle_pos_of_no_outer_collision_internal
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (hk : k b=0 ∨ k b=4) (hzero : ¬OuterSourceCollision p b)
    (hb0 : 0 < b.val) (hb1 : b.val+1 < K) : 1 ≤ weightedMiddle p b := by
  let r0 : Fin (extraDegree (k b) 0) :=
    ⟨0,by rw [rootDegree_eq_one (k b) hk 0];decide⟩
  let r1 : Fin (extraDegree (k b) 1) :=
    ⟨0,by rw [rootDegree_eq_one (k b) hk 1];decide⟩
  exact weightedMiddle_pos_of_external_outer_root_ports p k W b r0 r1
    (root_outer_mate_external_of_no_collision p k W b hzero 0 r0)
    (root_outer_mate_external_of_no_collision p k W b hzero 1 r1) hb0 hb1

/-- The repeated zero-loss exception is impossible at a chronological
internal copy: the actual trace ports force positive middle mass. -/
theorem weightedMiddle_pos_of_repeated_zero_loss_internal
    {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (k : Fin K → Fin 5) (W : Pairing p k) (b : Fin K)
    (hk0 : k b=0) (hL : circleLoss p b=0)
    (hb0 : 0 < b.val) (hb1 : b.val+1 < K) : 1 ≤ weightedMiddle p b :=
  weightedMiddle_pos_of_no_outer_collision_internal p k W b (Or.inl hk0)
    ((circleLoss_eq_zero_iff p b).mp hL) hb0 hb1

end EllipsoidFitting.Graph.InitialRootedWick

end

/-! ## `forced_trace_seed` -/

section

/-! # Regular trace circles supply their actual mate for free

A physical trace fiber contains exactly its two original outer root slots.
Normal-circle classification therefore forces that precise edge. There is
no separately stored root matching or target-slot address in this seed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

/-- This implication needs only the actual trace fiber, with no proper
source assumption or marked-sector hypothesis. -/
theorem trace_singleton_forces_actual_edge {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0)) (b : Fin K)
    (hclass : ∀ c,circleClass p c=circleClass p (Sum.inr b) → c=Sum.inr b) :
    W.val.val (traceSlot τ b false)=traceSlot τ b true := by
  have hc := mate_preserves_physicalCircleClass p W (traceSlot τ b false)
  rw [slotCircle_traceSlot] at hc
  have hm := hclass _ hc
  obtain ⟨u,hu⟩ := (physicalCircleFiberEquiv τ (Sum.inr b)).surjective
    ⟨W.val.val (traceSlot τ b false),hm⟩
  have hu' : traceSlot τ b u=W.val.val (traceSlot τ b false) := congrArg Subtype.val hu
  cases u with
  | false =>
    exact False.elim (W.val.property.2 _ (congrArg Sigma.fst hu'.symm))
  | true => exact hu'.symm

theorem trace_singleton_forces_both_actual_edges {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0)) (b : Fin K)
    (hclass : ∀ c,circleClass p c=circleClass p (Sum.inr b) → c=Sum.inr b)
    (u : Bool) : W.val.val (traceSlot τ b u)=traceSlot τ b (!u) := by
  have he := trace_singleton_forces_actual_edge p W b hclass
  cases u with
  | false => exact he
  | true =>
    have hh := congrArg W.val.val he
    rw [W.val.property.1] at hh
    exact hh.symm

/-- The chronological no-middle/no-local-loss predicate really supplies
this root seed; the target is not a hypothesis of the decoder. -/
theorem regular_trace_forces_actual_edge {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0)) (hK : 1 < K) (b : Fin K)
    (hreg : RegularCircleClass p (circleClass p (Sum.inr b))) (u : Bool) :
    W.val.val (traceSlot τ b u)=traceSlot τ b (!u) :=
  trace_singleton_forces_both_actual_edges p W b
    (trace_class_singleton_of_regular p hK b hreg) u

/-- Two actual patterns with the same retained regular trace circle agree
on both literal seed mates, without comparing any root-matching code. -/
theorem regular_trace_seed_eq_across_patterns {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hK : 1 < K) (b : Fin K)
    (hp : RegularCircleClass p (circleClass p (Sum.inr b)))
    (hq : RegularCircleClass q (circleClass q (Sum.inr b))) (u : Bool) :
    W.val.val (traceSlot τ b u)=V.val.val (traceSlot τ b u) := by
  rw [regular_trace_forces_actual_edge p W hK b hp u,
    regular_trace_forces_actual_edge q V hK b hq u]

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end
