import graph.vertical.initial.target_tape_count
import graph.vertical.initial.normal.component_trace_seed
import graph.vertical.initial.cycle.walk
import graph.vertical.initial.seeded.cycle
import graph.vertical.initial.actual.seeded_cycle
import Mathlib.Algebra.Order.BigOperators.Group.List
import graph.vertical.initial.seeded.cycle_state_update

/-!
# Tape step sync

This module collects the following parts, each in its own section:

- `old_row_closure`: A known cycle port closes its entire normal old-row class
- `flag_table`: A concrete ternary per-port flag writer
- `block_flags`: One finite flag table supports every distinct processed cycle
- `block_cost`: Actual global target cost of distinct seeded cycle blocks
- `flag_support`: Packet-known rows consume no exploration flags
- `tape_step_sync`: One common address tape synchronizes a complete cycle step
-/

/-! ## `old_row_closure` -/

section

/-! # A known cycle port closes its entire normal old-row class

A cycle supplies an original mate equality at an arbitrary old-row port.
The original source colors make this a cross-row entry, even at an
irregular circle. The fixed normal row cell then recovers both actual
physical rows without storing a partner-row address.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport RootSkeleton

/-- An original mate equality at any old-row port, together with the common
normal row cell, reconstructs both rows of its actual sample class. -/
theorem normalComponentCode_determines_both_rows_of_known_old_port
    {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hpRepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (hqRepeat : ∀ A : Quotient q.square,rowFirst q A< rowLast q A)
    (R : Finset (RowOccurrence τ)) (hRp : R⊆normalRows p) (hRq : R⊆normalRows q)
    (a : R) (old : OldRow τ) (ha : a.val=Sum.inl old)
    (z : FullSlots τ) (hz : slotRow τ z=a.val)
    (hseed : W.val.val z=V.val.val z)
    (hcode : normalComponentCode p W hshape hpRepeat R hRp a=
      normalComponentCode q V hshape hqRepeat R hRq a) :
    normalRowPartner p hpRepeat R hRp a=normalRowPartner q hqRepeat R hRq a ∧
      ∀ x : FullRowClassSlot,
        W.val.val (fullRowClassSlot τ hshape a.val
          (normalRowPartner p hpRepeat R hRp a) x)=
        V.val.val (fullRowClassSlot τ hshape a.val
          (normalRowPartner q hqRepeat R hRq a) x) := by
  obtain ⟨x,hx⟩ := slot_eq_sourceRowSlot_of_factorRow_eq τ (fun _ => 0)
    old z (hz.trans ha)
  let n := (fullRowSlotCoordinates τ hshape z).2
  have hs : fullRowSlot τ hshape a.val n=z :=
    (fullRowSlot_of_row τ hshape z a.val hz).symm
  apply fullRowMateCode_determines_both_rows_from_cross_enter p q W V hshape
    a.val (normalRowPartner p hpRepeat R hRp a) (normalRowPartner q hqRepeat R hRq a)
    (normalRowPartner_spec p hpRepeat R hRp a)
    (normalRowPartner_spec q hqRepeat R hRq a) n
  · simpa only [hs] using hseed
  · rw [hs,hx,ha]
    exact source_slot_mate_row_ne_self p (fun _ => 0) W old.1 old.2 x
  · exact hcode

/-- The whole-cycle closure step for an arbitrary normal old row. Only one
of its original mates must already be known; all four are then recovered. -/
theorem normalComponentCode_determines_old_row_of_known_port
    {K : ℕ} {τ : Fin K → FramedShape}
    (p q : Pattern τ) (W : Pairing p (fun _ => 0)) (V : Pairing q (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b))
    (hpRepeat : ∀ A : Quotient p.square,rowFirst p A< rowLast p A)
    (hqRepeat : ∀ A : Quotient q.square,rowFirst q A< rowLast q A)
    (R : Finset (RowOccurrence τ)) (hRp : R⊆normalRows p) (hRq : R⊆normalRows q)
    (a : R) (old : OldRow τ) (ha : a.val=Sum.inl old)
    (z : FullSlots τ) (hz : slotRow τ z=a.val)
    (hseed : W.val.val z=V.val.val z)
    (hcode : normalComponentCode p W hshape hpRepeat R hRp a=
      normalComponentCode q V hshape hqRepeat R hRq a) :
    ∀ s : Fin 4,W.val.val (fullRowSlot τ hshape a.val s)=
      V.val.val (fullRowSlot τ hshape a.val s) := by
  have hh := normalComponentCode_determines_both_rows_of_known_old_port
    p q W V hshape hpRepeat hqRepeat R hRp hRq a old ha z hz hseed hcode
  intro s
  exact hh.2 (0,s)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `flag_table` -/

section

/-! # A concrete ternary per-port flag writer

The table has exactly three states: unseen, new target, and forced close.
A cycle patches only its actual unknown query sources using its computed
edge output. No pairing is queried by this table update. Unvisited ports
are preserved, so disjoint later cycles preserve earlier replay flags.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.CycleWalk

section
variable {A : Type} [DecidableEq A]

abbrev FlagTable (A : Type) := A→ Option Bool

def flagClose (flags : FlagTable A) (u : A) : Bool := (flags u).getD false

/-- Earlier list entries take precedence. Actual repeated sources would
have the same target, but cycle query injectivity excludes them as well. -/
def patchFlagList (known : A→ Option A) (closing : A) :
    List (A×A)→ FlagTable A→ FlagTable A
  | [],flags => flags
  | e::es,flags => fun u =>
      if known e.1=none ∧ u=e.1 then some (decide (e.2=closing))
      else patchFlagList known closing es flags u

/-- Only genuine unknown sources in the supplied edge output are written. -/
theorem patchFlagList_eq_of_no_query (known : A→ Option A) (closing : A)
    (es : List (A×A)) (flags : FlagTable A) (u : A)
    (hu : ¬∃ e∈es,e.1=u ∧ known u=none) :
    patchFlagList known closing es flags u=flags u := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hhead : ¬(known e.1=none ∧ u=e.1) := by
      rintro ⟨hk,he⟩
      apply hu
      exact ⟨e,List.mem_cons_self,he.symm,by simpa only [he] using hk⟩
    have htail : ¬∃ e∈es,e.1=u ∧ known u=none := by
      rintro ⟨e,he,hs,hk⟩
      exact hu ⟨e,List.mem_cons_of_mem _ he,hs,hk⟩
    simp only [patchFlagList,ite_eq_right hhead]
    exact ih htail

theorem patchFlagList_eq_of_known (known : A→ Option A) (closing : A)
    (es : List (A×A)) (flags : FlagTable A) (u v : A) (hk : known u=some v) :
    patchFlagList known closing es flags u=flags u := by
  apply patchFlagList_eq_of_no_query
  rintro ⟨e,_,_,hn⟩
  rw [hk] at hn
  cases hn

/-- The stored tag is correct at every actual unknown query. This follows
from the concrete writer, rather than assuming a correct global table. -/
theorem patchFlagList_at_actual_query (P : A→ A) (known : A→ Option A)
    (closing : A) (es : List (A×A)) (flags : FlagTable A)
    (hsound : ∀ e∈es,e.2=P e.1) (u : A)
    (hquery : ∃ e∈es,e.1=u) (hk : known u=none) :
    patchFlagList known closing es flags u=some (closeFlags P closing u) := by
  induction es with
  | nil => simp at hquery
  | cons e es ih =>
    by_cases hu : u=e.1
    · have he := hsound e List.mem_cons_self
      have hknown : known e.1=none := by simpa only [hu] using hk
      simp only [patchFlagList,hknown,hu,and_self,ite_true,he,closeFlags]
    · have hhead : ¬(known e.1=none ∧ u=e.1) := fun h => hu h.2
      simp only [patchFlagList,ite_eq_right hhead]
      apply ih
      · intro e he
        exact hsound e (List.mem_cons_of_mem _ he)
      · obtain ⟨f,hf,hfu⟩ := hquery
        rcases List.mem_cons.mp hf with hf|hf
        · subst f
          exact (hu hfu.symm).elim
        · exact ⟨f,hf,hfu⟩

/-- Turning a written table into the reader's Boolean lookup supplies the
local replay condition on exactly the unknown recorded source ports. -/
theorem flagClose_patchFlagList_actual (P : A→ A) (known : A→ Option A)
    (closing : A) (es : List (A×A)) (flags : FlagTable A)
    (hsound : ∀ e∈es,e.2=P e.1) :
    ∀ e∈es,known e.1=none →
      flagClose (patchFlagList known closing es flags) e.1=closeFlags P closing e.1 := by
  intro e he hk
  unfold flagClose
  rw [patchFlagList_at_actual_query P known closing es flags hsound e.1 ⟨e,he,rfl⟩ hk]
  rfl

/-- Every literal port needs only the SAME three-state local alphabet
already included in the enriched row-cell budget. -/
noncomputable def flagCellEquiv : Option Bool≃Fin 3 :=
  Fintype.equivFinOfCardEq (by decide)

omit [DecidableEq A] in
theorem flagTable_code_injective :
    Function.Injective (fun flags : FlagTable A => fun u => flagCellEquiv (flags u)) := by
  intro flags tags h
  funext u
  exact flagCellEquiv.injective (congrFun h u)

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.CycleWalk

namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle
open CycleWalk
section
variable {C : Type} [Fintype C] [DecidableEq C]

/-- The actual seeded record replays from its CONSTRUCTED flag table.
The update uses only common known data, closing port and output edges. -/
theorem writeSeededCycle_replay_from_written_flags (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool))
    (hsound : ∀ u v,known u=some v → P.val u=v)
    (x : C×Bool) (r : Record (C×Bool)) (hw : writeSeededCycle P known x=some r)
    (flags : FlagTable (C×Bool)) (suffix : List (C×Bool)) :
    readSeededCycle known (flagClose (patchFlagList known (flipPort x) r.edges flags))
      x (P.val x) (r.targets++suffix)=some (r.edges,suffix) := by
  apply writeSeededCycle_replay_of_local_flags P known _ hsound x r hw
  exact flagClose_patchFlagList_actual P.val known (flipPort x) r.edges flags
    (writeSeededCycle_edges_actual P known x r hw)

/-- Patching a different actual component cannot change any table entry in
this previously visited component. This applies in particular to all its
unknown-query flags, whatever dictionaries the two cycles used. -/
theorem patchFlagList_preserves_other_component (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x y : C×Bool)
    (r : Record (C×Bool)) (hw : writeSeededCycle P known y=some r)
    (flags : FlagTable (C×Bool)) (u : C×Bool)
    (hu : (mateNodeSetoid P).r x.1 u.1)
    (hxy : ¬(mateNodeSetoid P).r x.1 y.1) :
    patchFlagList known (flipPort y) r.edges flags u=flags u := by
  apply patchFlagList_eq_of_no_query
  rintro ⟨e,he,heu,_⟩
  obtain ⟨i,hi,hie⟩ := List.mem_iff_getElem.mp he
  have hy := writeSeededCycle_query_component P known y r hw ⟨i,hi⟩
  have hrel : (mateNodeSetoid P).r y.1 u.1 := by simpa only [hie,heu] using hy
  exact hxy ((mateNodeSetoid P).trans hu ((mateNodeSetoid P).symm hrel))

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

end

/-! ## `block_flags` -/

section

/-! # One finite flag table supports every distinct processed cycle

A list of actual seeded writes on different physical components writes its
local closing/new-target decisions into one ternary per-port table. Later
cycles preserve all earlier component entries. Thus every event replays
using that FINAL table, not a separate pairing-dependent flag oracle.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle
open CycleWalk

structure SeededBlock (C : Type) where
  known : (C×Bool)→ Option (C×Bool)
  seed : C×Bool
  record : Record (C×Bool)

section
variable {C : Type} [Fintype C] [DecidableEq C]

def SeededBlock.Valid (P : PlainMatching (C×Bool)) (b : SeededBlock C) : Prop :=
  writeSeededCycle P b.known b.seed=some b.record

def writeBlockFlags : List (SeededBlock C)→ FlagTable (C×Bool)→ FlagTable (C×Bool)
  | [],flags => flags
  | b::bs,flags => writeBlockFlags bs
      (patchFlagList b.known (flipPort b.seed) b.record.edges flags)

def totalBlockTargets (bs : List (SeededBlock C)) : List (C×Bool) :=
  bs.flatMap (fun b => b.record.targets)

/-- A list of actual cycles outside x's component preserves every flag
entry in that component, independently of the dictionaries they used. -/
theorem writeBlockFlags_preserves_component (P : PlainMatching (C×Bool))
    (bs : List (SeededBlock C)) (hvalid : ∀ b∈bs,b.Valid P)
    (x u : C×Bool) (hu : (mateNodeSetoid P).r x.1 u.1)
    (hsep : ∀ b∈bs,¬(mateNodeSetoid P).r x.1 b.seed.1)
    (flags : FlagTable (C×Bool)) : writeBlockFlags bs flags u=flags u := by
  induction bs generalizing flags with
  | nil => rfl
  | cons b bs ih =>
    have hv : ∀ a∈bs,a.Valid P := fun a ha => hvalid a (List.mem_cons_of_mem _ ha)
    have hs : ∀ a∈bs,¬(mateNodeSetoid P).r x.1 a.seed.1 :=
      fun a ha => hsep a (List.mem_cons_of_mem _ ha)
    rw [writeBlockFlags,ih hv hs]
    exact patchFlagList_preserves_other_component P b.known x b.seed b.record
      (hvalid b List.mem_cons_self) flags u hu (hsep b List.mem_cons_self)

/-- Every actual unknown query is tagged correctly in the FINAL common
table. Component separation and writer control flow prove non-overwriting. -/
theorem writeBlockFlags_local_conditions (P : PlainMatching (C×Bool))
    (bs : List (SeededBlock C)) (hvalid : ∀ b∈bs,b.Valid P)
    (hsep : bs.Pairwise (fun b c => ¬(mateNodeSetoid P).r b.seed.1 c.seed.1))
    (flags : FlagTable (C×Bool)) :
    ∀ b∈bs,∀ e∈b.record.edges,b.known e.1=none →
      flagClose (writeBlockFlags bs flags) e.1=closeFlags P.val (flipPort b.seed) e.1 := by
  induction bs generalizing flags with
  | nil => simp
  | cons b bs ih =>
    have hv : ∀ a∈bs,a.Valid P := fun a ha => hvalid a (List.mem_cons_of_mem _ ha)
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hsep
    intro a ha e he hk
    rcases List.mem_cons.mp ha with ha|ha
    · subst a
      obtain ⟨i,hi,hie⟩ := List.mem_iff_getElem.mp he
      have hcomp := writeSeededCycle_query_component P b.known b.seed b.record
        (hvalid b List.mem_cons_self) ⟨i,hi⟩
      have hu : (mateNodeSetoid P).r b.seed.1 e.1.1 := by simpa only [hie] using hcomp
      have hp := writeBlockFlags_preserves_component P bs hv b.seed e.1 hu hhead
        (patchFlagList b.known (flipPort b.seed) b.record.edges flags)
      change (writeBlockFlags bs
        (patchFlagList b.known (flipPort b.seed) b.record.edges flags) e.1).getD false=_
      rw [hp]
      exact flagClose_patchFlagList_actual P.val b.known (flipPort b.seed) b.record.edges
        flags (writeSeededCycle_edges_actual P b.known b.seed b.record
          (hvalid b List.mem_cons_self)) e he hk
    · exact ih hv htail
        (patchFlagList b.known (flipPort b.seed) b.record.edges flags) a ha e he hk

/-- Each event replays against the final global flag table and any suffix
of its target tape. Only the block's actual dictionary must be sound. -/
theorem writeBlockFlags_replay_event (P : PlainMatching (C×Bool))
    (bs : List (SeededBlock C)) (hvalid : ∀ b∈bs,b.Valid P)
    (hsep : bs.Pairwise (fun b c => ¬(mateNodeSetoid P).r b.seed.1 c.seed.1))
    (flags : FlagTable (C×Bool)) (b : SeededBlock C) (hb : b∈bs)
    (hsound : ∀ u v,b.known u=some v → P.val u=v) (suffix : List (C×Bool)) :
    readSeededCycle b.known (flagClose (writeBlockFlags bs flags)) b.seed (P.val b.seed)
      (b.record.targets++suffix)=some (b.record.edges,suffix) := by
  apply writeSeededCycle_replay_of_local_flags P b.known _ hsound b.seed b.record (hvalid b hb)
  exact writeBlockFlags_local_conditions P bs hvalid hsep flags b hb

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

end

/-! ## `block_cost` -/

section

/-! # Actual global target cost of distinct seeded cycle blocks

The true local writer costs add over a component-separated block list.
Distinct physical mate components have distinct quotient labels, so their
sum is at most the actual full continuation sum. This is a cost theorem
for actual blocks, independent of the still separate global decoder.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle
open CycleWalk FinitePartitionContinuation

variable {C : Type} [Fintype C] [DecidableEq C]

omit [DecidableEq C] in
/-- The generic minimal alternating period equals the cardinality of its
actual physical quotient fiber, including one-node components. -/
theorem cycleLength_eq_quotient_fiber_card (P : PlainMatching (C×Bool)) (x : C×Bool) :
    cycleLength P x=(fiberSupport (Quotient.mk (mateNodeSetoid P))
      (Quotient.mk (mateNodeSetoid P) x.1)).card := by
  rw [cycleLength_eq_component_card]
  have hp (c : C) : (mateNodeSetoid P).r x.1 c ↔
      c∈fiberSupport (Quotient.mk (mateNodeSetoid P)) (Quotient.mk (mateNodeSetoid P) x.1) := by
    simp only [fiberSupport,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => Quotient.sound ((mateNodeSetoid P).symm h),
      fun h => (mateNodeSetoid P).symm (Quotient.exact h)⟩
  let e : {c : C // (mateNodeSetoid P).r x.1 c} ≃
      ↥(fiberSupport (Quotient.mk (mateNodeSetoid P)) (Quotient.mk (mateNodeSetoid P) x.1)) :=
    Equiv.subtypeEquiv (Equiv.refl _) hp
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr e

omit [Fintype C] [DecidableEq C] in
/-- Actual separated blocks cannot charge the same mate component twice. -/
theorem seededBlock_classes_nodup (P : PlainMatching (C×Bool))
    (bs : List (SeededBlock C))
    (hsep : bs.Pairwise (fun b c => ¬(mateNodeSetoid P).r b.seed.1 c.seed.1)) :
    (bs.map (fun b => Quotient.mk (mateNodeSetoid P) b.seed.1)).Nodup := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hsep
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨c,hc,he⟩ := List.mem_map.mp hm
      exact hhead c hc (Quotient.exact he.symm)
    · exact ih htail

omit [Fintype C] [DecidableEq C] in
private theorem totalBlockTargets_length (bs : List (SeededBlock C)) :
    (totalBlockTargets bs).length=(bs.map (fun b => b.record.targets.length)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [totalBlockTargets] using congrArg (fun n => b.record.targets.length+n) ih

/-- The final address stream pays each genuine physical mate cycle at
most once. No asserted global encoder or counting inequality is used. -/
theorem totalBlockTargets_length_le_continuationCost
    (P : PlainMatching (C×Bool)) (bs : List (SeededBlock C))
    (hvalid : ∀ b∈bs,b.Valid P)
    (hsep : bs.Pairwise (fun b c => ¬(mateNodeSetoid P).r b.seed.1 c.seed.1)) :
    (totalBlockTargets bs).length≤ continuationCost (Quotient.mk (mateNodeSetoid P)) := by
  let cls : SeededBlock C→ Quotient (mateNodeSetoid P) := fun b => Quotient.mk _ b.seed.1
  let cost : Quotient (mateNodeSetoid P)→ℕ := fun a =>
    (fiberSupport (Quotient.mk (mateNodeSetoid P)) a).card-2
  have hnd : (bs.map cls).Nodup := seededBlock_classes_nodup P bs hsep
  have hlocal (b : SeededBlock C) (hb : b∈bs) : b.record.targets.length≤ cost (cls b) := by
    have h := writeSeededCycle_target_length_le P b.known b.seed b.record (hvalid b hb)
    rw [cycleLength_eq_quotient_fiber_card] at h
    exact h
  calc
    (totalBlockTargets bs).length = (bs.map (fun b => b.record.targets.length)).sum :=
      totalBlockTargets_length bs
    _ ≤ (bs.map (fun b => cost (cls b))).sum := List.sum_le_sum hlocal
    _ = ∑ a∈(bs.map cls).toFinset,cost a := by
      simpa only [List.map_map,Function.comp_def] using (List.sum_toFinset cost hnd).symm
    _ ≤ ∑ a : Quotient (mateNodeSetoid P),cost a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = continuationCost (Quotient.mk (mateNodeSetoid P)) := rfl

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

namespace EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport OriginalEstimatesProof RootSkeleton
open AlternatingCycle CycleWalk FinitePartitionContinuation

variable {K : ℕ} (τ : Fin K → FramedShape) (hshape : ∀ b,ProperHorizontalShape (τ b))

/-- The flat generic quotient cost is exactly the original raw pairing's
physical mate continuation cost; no marks are discarded. -/
theorem flatPhysicalPairing_continuationCost_eq (W : RawPairing τ (fun _ => 0)) :
    continuationCost (Quotient.mk (mateNodeSetoid (flatPhysicalPairing τ hshape W)))=
      mateCircleContinuationCost W := by
  rw [flatPhysicalPairing_mateNodeSetoid]
  unfold continuationCost mateCircleContinuationCost
  apply Finset.sum_congr
  · ext a
    simp
  · intro a _
    have hf : fiberSupport (Quotient.mk (mateCircleSetoid W)) a=mateCircleSupport W a := by
      ext c
      simp only [fiberSupport,mateCircleSupport,Finset.mem_filter,Finset.mem_univ,true_and]
    exact congrArg (fun s : Finset (TraceCircleIndex τ) => s.card-2) hf

theorem actualBlockTargets_length_le_mateCircleContinuationCost
    (W : RawPairing τ (fun _ => 0)) (bs : List (SeededBlock (TraceCircleIndex τ)))
    (hvalid : ∀ b∈bs,b.Valid (flatPhysicalPairing τ hshape W))
    (hsep : bs.Pairwise (fun b c => ¬(mateCircleSetoid W).r b.seed.1 c.seed.1)) :
    (totalBlockTargets bs).length≤ mateCircleContinuationCost W := by
  rw [←flatPhysicalPairing_continuationCost_eq τ hshape W]
  apply totalBlockTargets_length_le_continuationCost _ bs hvalid
  rw [flatPhysicalPairing_mateNodeSetoid]
  exact hsep

/-- The actual completed block stream plus the original-minimal root seed
budget is paid by the already proved J+L ledger. Block validity and actual
component separation are structural schedule properties, not cost premises. -/
theorem completedBlockTargets_and_root_seed_cost_le
    (p : Pattern τ) (k : Fin K→ Fin 5) (hm : AllSectorMarked p k) (W : Pairing p k)
    (z : ∀ b,LiteralMark (τ b))
    (hk : ∀ b,CompatibleLiteralMark (τ b) (k b) (z b))
    (hM : (literalMarks τ z).Realized p) (hK : 1< K)
    (bs : List (SeededBlock (TraceCircleIndex τ)))
    (hvalid : ∀ b∈bs,b.Valid (flatPhysicalPairing τ hshape (allRootsPairing p k hm W).val))
    (hsep : bs.Pairwise (fun b c =>
      ¬(mateCircleSetoid (allRootsPairing p k hm W).val).r b.seed.1 c.seed.1)) :
    (totalBlockTargets bs).length+
        (rootCrossSeedCopies (minimalPattern W (literalMarks τ z) hM)).card≤
      (∑ b : Fin K,(middleCircleClasses (minimalPattern W (literalMarks τ z) hM) b).card)+
        (∑ b : Fin K,circleLoss (minimalPattern W (literalMarks τ z) hM) b) := by
  have hcost := actualBlockTargets_length_le_mateCircleContinuationCost τ hshape
    (allRootsPairing p k hm W).val bs hvalid hsep
  exact (Nat.add_le_add_right hcost _).trans
    (completed_mate_cycle_and_root_seed_cost_le p k hm W z hk hM hK)

end EllipsoidFitting.Graph.InitialRootedWick.CompletedTrace

end

/-! ## `flag_support` -/

section

/-! # Packet-known rows consume no exploration flags

All actual cycle dictionaries include the rows decoded by the initial
role packet. A flag writer only patches unknown inputs, so a port known
in every event retains its initial unseen cell. The final table is thus
supported only on the normal-row domain already budgeted by row cells.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle
open CycleWalk

section
variable {C : Type} [Fintype C] [DecidableEq C]

omit [Fintype C] in
/-- This preservation is a property of the concrete table writer and
requires no matching, valid-cycle or disjoint-component premise. -/
theorem writeBlockFlags_preserves_always_known (bs : List (SeededBlock C))
    (flags : FlagTable (C×Bool)) (u : C×Bool)
    (hknown : ∀ b∈bs,∃ v,b.known u=some v) : writeBlockFlags bs flags u=flags u := by
  induction bs generalizing flags with
  | nil => rfl
  | cons b bs ih =>
    have ht : ∀ a∈bs,∃ v,a.known u=some v := fun a ha => hknown a (List.mem_cons_of_mem _ ha)
    rw [writeBlockFlags,ih _ ht]
    obtain ⟨v,hv⟩ := hknown b List.mem_cons_self
    exact patchFlagList_eq_of_known b.known (flipPort b.seed) b.record.edges flags u v hv

omit [Fintype C] in
/-- Initial packet-known ports stay unseen throughout the complete writer.
This is how their extra ternary factors are excluded from the alphabet. -/
theorem writeBlockFlags_supported_on_rows {R : Type} [DecidableEq R]
    (row : C×Bool→ R) (normal : Finset R) (bs : List (SeededBlock C))
    (hknown : ∀ b∈bs,∀ u,row u∉normal → ∃ v,b.known u=some v)
    (u : C×Bool) (hu : row u∉normal) :
    writeBlockFlags bs (fun _ => none) u=none :=
  writeBlockFlags_preserves_always_known bs (fun _ => none) u
    (fun b hb => hknown b hb u hu)

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

end

/-! ## `tape_step_sync` -/

section

/-! # One common address tape synchronizes a complete cycle step

Global codes need not store the number of addresses in each cycle. The
same reader on the same remaining tape recovers both the edge output and
the untouched suffix. Thus it synchronizes boundaries in the global tape,
the computed processed-node/dictionary update, and the entire component.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle
open CycleWalk

section
variable {C : Type} [Fintype C] [DecidableEq C]

/-- Equality of complete remaining tapes, rather than a supplied equality
of their per-cycle prefixes, determines the actual cycle boundary. -/
theorem writeSeededCycle_common_tape_split
    (P V : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (close : (C×Bool)→ Bool)
    (hknownP : ∀ u v,known u=some v → P.val u=v)
    (hknownV : ∀ u v,known u=some v → V.val u=v)
    (x : C×Bool) (r s : Record (C×Bool))
    (hwP : writeSeededCycle P known x=some r)
    (hwV : writeSeededCycle V known x=some s)
    (hflagsP : ∀ e∈r.edges,known e.1=none →
      close e.1=closeFlags P.val (flipPort x) e.1)
    (hflagsV : ∀ e∈s.edges,known e.1=none →
      close e.1=closeFlags V.val (flipPort x) e.1)
    (hseed : P.val x=V.val x) (suffixP suffixV : List (C×Bool))
    (htape : r.targets++suffixP=s.targets++suffixV) :
    r.edges=s.edges ∧ suffixP=suffixV := by
  have hP := writeSeededCycle_replay_of_local_flags P known close hknownP
    x r hwP hflagsP suffixP
  have hV := writeSeededCycle_replay_of_local_flags V known close hknownV
    x s hwV hflagsV suffixV
  rw [hseed,htape] at hP
  have he : (r.edges,suffixP)=(s.edges,suffixV) := Option.some.inj (hP.symm.trans hV)
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

/-- The processed-node and symmetric dictionary updates are common after
one cycle, even though the number of target addresses was not stored. -/
theorem writeSeededCycle_common_tape_updates
    (P V : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (close : (C×Bool)→ Bool)
    (hknownP : ∀ u v,known u=some v → P.val u=v)
    (hknownV : ∀ u v,known u=some v → V.val u=v)
    (x : C×Bool) (r s : Record (C×Bool))
    (hwP : writeSeededCycle P known x=some r)
    (hwV : writeSeededCycle V known x=some s)
    (hflagsP : ∀ e∈r.edges,known e.1=none →
      close e.1=closeFlags P.val (flipPort x) e.1)
    (hflagsV : ∀ e∈s.edges,known e.1=none →
      close e.1=closeFlags V.val (flipPort x) e.1)
    (hseed : P.val x=V.val x) (suffixP suffixV : List (C×Bool))
    (htape : r.targets++suffixP=s.targets++suffixV) (Z : Finset C) :
    suffixP=suffixV ∧
      processedCycleUpdate Z x (P.val x) r=processedCycleUpdate Z x (V.val x) s ∧
      readerCycleDictionary known x (P.val x) r=readerCycleDictionary known x (V.val x) s ∧
      ∀ y : C×Bool,y.1∈readerCycleNodes x (P.val x) r → V.val y=P.val y := by
  obtain ⟨he,ht⟩ := writeSeededCycle_common_tape_split P V known close hknownP hknownV
    x r s hwP hwV hflagsP hflagsV hseed suffixP suffixV htape
  have hu := readerCycle_updates_eq_of_inputs_eq known known x (P.val x) r s rfl he
  refine ⟨ht,?_,?_,?_⟩
  · simp only [processedCycleUpdate,hseed,readerCycleNodes,readerCycleEdges,he]
  · simpa only [hseed] using hu.2
  · intro y hy
    exact writeSeededCycle_same_edges_determine_component P V known known x r s hwP hwV
      hseed he y ((readerCycleNodes_mem_iff P known x r hwP y.1).mp hy)

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

end
