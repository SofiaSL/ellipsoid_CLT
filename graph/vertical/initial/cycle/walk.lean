import graph.vertical.initial.cycle.dictionary_update
import graph.vertical.initial.seeded.cycle_writer

/-!
# Walk

This module collects the following parts, each in its own section:

- `walk_footprint`: Actual writer queries follow the seeded alternating walk
- `walk_local_flags`: Replay from flags at actual unknown queries
-/

/-! ## `walk_footprint` -/

section

/-! # Actual writer queries follow the seeded alternating walk

Every recorded edge is located at its genuine iterate index. Successful
termination supplies the first-return footprint itself; it is not assumed
as a decoder premise. Consequently a writer on two-port matching nodes
queries each physical node, and hence each literal input port, at most once.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.CycleWalk

section
variable {A : Type} [DecidableEq A]

/-- Exact ordered footprint, including the actual mate at every query. -/
theorem writeWalk_edge_at (P other : A→ A) (known : A→ Option A)
    (seed : A) (n : ℕ) (u : A) (r : Record A)
    (hw : writeWalk P other known seed n u=some r) (i : ℕ) (hi : i< r.edges.length) :
    r.edges[i]'hi=((advance P other)^[i] u,P ((advance P other)^[i] u)) := by
  induction n generalizing u r i with
  | zero =>
    by_cases hu : u=seed
    · simp only [writeWalk,hu,ite_true,Option.some.injEq] at hw
      cases hw
      simp at hi
    · simp [writeWalk,hu] at hw
  | succ n ih =>
    by_cases hu : u=seed
    · simp only [writeWalk,hu,ite_true,Option.some.injEq] at hw
      cases hw
      simp at hi
    · cases hs : writeWalk P other known seed n (other (P u)) with
      | none => simp [writeWalk,hu,hs] at hw
      | some s =>
        have he : r=⟨(u,P u)::s.edges,targetRecord P known (other seed) u++s.targets⟩ := by
          simpa [writeWalk,hu,hs] using hw.symm
        cases he
        cases i with
        | zero => rfl
        | succ i =>
          have hi' : i< s.edges.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi
          change s.edges[i]'hi'=((advance P other)^[i+1] u,P ((advance P other)^[i+1] u))
          rw [Function.iterate_succ_apply]
          exact ih (other (P u)) s hs i hi'

/-- A successful writer proves return at its actual record length and
excludes every earlier return, irrespective of the fuel supplied. -/
theorem writeWalk_return_footprint (P other : A→ A) (known : A→ Option A)
    (seed : A) (n : ℕ) (u : A) (r : Record A)
    (hw : writeWalk P other known seed n u=some r) :
    (advance P other)^[r.edges.length] u=seed ∧
      ∀ i< r.edges.length,(advance P other)^[i] u≠seed := by
  induction n generalizing u r with
  | zero =>
    by_cases hu : u=seed
    · simp only [writeWalk,hu,ite_true,Option.some.injEq] at hw
      cases hw
      exact ⟨hu,by simp⟩
    · simp [writeWalk,hu] at hw
  | succ n ih =>
    by_cases hu : u=seed
    · simp only [writeWalk,hu,ite_true,Option.some.injEq] at hw
      cases hw
      exact ⟨hu,by simp⟩
    · cases hs : writeWalk P other known seed n (other (P u)) with
      | none => simp [writeWalk,hu,hs] at hw
      | some s =>
        have he : r=⟨(u,P u)::s.edges,targetRecord P known (other seed) u++s.targets⟩ := by
          simpa [writeWalk,hu,hs] using hw.symm
        cases he
        obtain ⟨hreturn,hbefore⟩ := ih (other (P u)) s hs
        constructor
        · change (advance P other)^[s.edges.length+1] u=seed
          rw [Function.iterate_succ_apply]
          exact hreturn
        · intro i hi
          cases i with
          | zero => exact hu
          | succ i =>
            have hi' : i< s.edges.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi
            change (advance P other)^[i+1] u≠seed
            rw [Function.iterate_succ_apply]
            exact hbefore i hi'

end

section Flat
variable {C : Type} [DecidableEq C] [Finite C]
open AlternatingCycle

/-- No successful record can run through a full repeated physical cycle:
the terminal seed would then have been encountered earlier. -/
theorem writeWalk_flat_length_lt_cycleLength (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (seed : C×Bool) (n : ℕ)
    (u : C×Bool) (r : Record (C×Bool))
    (hw : writeWalk P.val flipPort known seed n u=some r) :
    r.edges.length< cycleLength P u := by
  obtain ⟨hreturn,hbefore⟩ := writeWalk_return_footprint P.val flipPort known seed n u r hw
  change (step P)^[r.edges.length] u=seed at hreturn
  change ∀ i< r.edges.length,(step P)^[i] u≠seed at hbefore
  by_contra hn
  have hL : cycleLength P u≤ r.edges.length := Nat.le_of_not_gt hn
  have hm : r.edges.length%cycleLength P u< r.edges.length :=
    lt_of_lt_of_le (Nat.mod_lt _ (cycleLength_pos P u)) hL
  have hmod : (step P)^[r.edges.length%cycleLength P u] u=seed := by
    change (step P)^[r.edges.length%Function.minimalPeriod (step P) u] u=seed
    rw [Function.iterate_mod_minimalPeriod_eq,hreturn]
  exact hbefore _ hm hmod

omit [Finite C] in
theorem writeWalk_flat_edge_at (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (seed : C×Bool) (n : ℕ)
    (u : C×Bool) (r : Record (C×Bool))
    (hw : writeWalk P.val flipPort known seed n u=some r) (i : ℕ) (hi : i< r.edges.length) :
    r.edges[i]'hi=((step P)^[i] u,P.val ((step P)^[i] u)) :=
  writeWalk_edge_at P.val flipPort known seed n u r hw i hi

/-- Every physical query node occurs at most once in the actual edge list.
This is derived from successful writer control flow and cycle geometry,
without a supplied record-length or no-repeat hypothesis. -/
theorem writeWalk_physical_queries_injective (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (seed : C×Bool) (n : ℕ)
    (u : C×Bool) (r : Record (C×Bool))
    (hw : writeWalk P.val flipPort known seed n u=some r) :
    Function.Injective (fun i : Fin r.edges.length => (r.edges[i.val]'i.isLt).1.1) := by
  intro i j hij
  have hlen := writeWalk_flat_length_lt_cycleLength P known seed n u r hw
  have hi := writeWalk_flat_edge_at P known seed n u r hw i.val i.isLt
  have hj := writeWalk_flat_edge_at P known seed n u r hw j.val j.isLt
  dsimp only at hij
  rw [hi,hj] at hij
  change ((step P)^[i.val] u).1=((step P)^[j.val] u).1 at hij
  have heq : (⟨i.val,lt_trans i.isLt hlen⟩ : Fin (cycleLength P u))=
      ⟨j.val,lt_trans j.isLt hlen⟩ := cyclePort_fst_injective P u hij
  have hval : i.val=j.val := congrArg (fun a : Fin (cycleLength P u) => a.val) heq
  exact Fin.ext hval

theorem writeWalk_input_queries_injective (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (seed : C×Bool) (n : ℕ)
    (u : C×Bool) (r : Record (C×Bool))
    (hw : writeWalk P.val flipPort known seed n u=some r) :
    Function.Injective (fun i : Fin r.edges.length => (r.edges[i.val]'i.isLt).1) := by
  intro i j hij
  exact writeWalk_physical_queries_injective P known seed n u r hw (congrArg Prod.fst hij)

end Flat
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.CycleWalk

namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle
variable {C : Type*} [Finite C]

/-- The finite successor really permutes all cycle visits, so mate targets
also exhaust the opposite ports of the seeded cycle. -/
theorem cycleNext_injective (P : PlainMatching (C×Bool)) (x : C×Bool) :
    Function.Injective (cycleNext P x) := by
  intro i j hij
  have hh := congrArg (cyclePort P x) hij
  simp only [cyclePort_next] at hh
  exact cyclePort_injective P x ((step P).injective hh)

theorem cycleNext_surjective (P : PlainMatching (C×Bool)) (x : C×Bool) :
    Function.Surjective (cycleNext P x) :=
  Finite.surjective_of_injective (cycleNext_injective P x)

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

end

/-! ## `walk_local_flags` -/

section

/-! # Replay from flags at actual unknown queries

A shared flag table need only agree with the cycle closing decision at
unknown ports queried by the successful writer. Entries at all other ports
are arbitrary. The reader still preserves any suffix of the global tape.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.CycleWalk

section
variable {A : Type} [DecidableEq A]

/-- A target query inspects its close flag only when its mate is unknown. -/
theorem readTarget_targetRecord_of_local_close
    (P : A→ A) (known : A→ Option A) (close : A→ Bool)
    (hsound : ∀ u v,known u=some v → P u=v) (closing u : A)
    (hclose : known u=none → close u=closeFlags P closing u)
    (suffix : List A) :
    readTarget known close closing u (targetRecord P known closing u++suffix)=
      some (P u,suffix) := by
  have he : readTarget known close closing u
      (targetRecord P known closing u++suffix)=
      readTarget known (closeFlags P closing) closing u
        (targetRecord P known closing u++suffix) := by
    cases hk : known u with
    | none => simp only [readTarget,hk,hclose hk]
    | some v => simp only [readTarget,hk]
  exact he.trans (readTarget_targetRecord P known hsound closing u suffix)

/-- Successful replay needs the shared close table only at the unknown
source ports of the recorded original edges. No global equality of flags
is required, and an arbitrary remaining address tape is preserved. -/
theorem writeWalk_replay_of_local_flags
    (P other : A→ A) (known : A→ Option A) (close : A→ Bool)
    (hsound : ∀ u v,known u=some v → P u=v) (seed : A)
    (n : ℕ) (u : A) (r : Record A)
    (hw : writeWalk P other known seed n u=some r)
    (hflags : ∀ e∈r.edges,known e.1=none →
      close e.1=closeFlags P (other seed) e.1)
    (suffix : List A) :
    readWalk other known close seed n u (r.targets++suffix)=
      some (r.edges,suffix) := by
  induction n generalizing u r with
  | zero =>
    by_cases hu : u=seed
    · simp only [writeWalk,hu,ite_true,Option.some.injEq] at hw
      cases hw
      simp [readWalk,hu]
    · simp [writeWalk,hu] at hw
  | succ n ih =>
    by_cases hu : u=seed
    · simp only [writeWalk,hu,ite_true,Option.some.injEq] at hw
      cases hw
      simp [readWalk,hu]
    · cases hr : writeWalk P other known seed n (other (P u)) with
      | none => simp [writeWalk,hu,hr] at hw
      | some s =>
        have he : r=⟨(u,P u)::s.edges,
            targetRecord P known (other seed) u++s.targets⟩ := by
          simpa [writeWalk,hu,hr] using hw.symm
        cases he
        have hhead : known u=none → close u=closeFlags P (other seed) u := by
          exact hflags (u,P u) (by simp)
        have htail : ∀ e∈s.edges,known e.1=none →
            close e.1=closeFlags P (other seed) e.1 := by
          intro e he hk
          exact hflags e (List.mem_cons.mpr (Or.inr he)) hk
        simp only [List.append_assoc]
        rw [readWalk,ite_eq_right hu,
          readTarget_targetRecord_of_local_close P known close hsound
            (other seed) u hhead (s.targets++suffix)]
        change (readWalk other known close seed n
          (other (P u)) (s.targets++suffix)).bind
            (fun rest => some ((u,P u)::rest.1,rest.2))=
              some ((u,P u)::s.edges,suffix)
        rw [ih (other (P u)) s hr htail]
        rfl

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.CycleWalk

namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle
open CycleWalk

section
variable {C : Type} [Fintype C] [DecidableEq C]

/-- A seeded actual cycle replays with one shared flag table that is correct
only at that writer's unknown queries. Flags outside the cycle are free. -/
theorem writeSeededCycle_replay_of_local_flags
    (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (close : (C×Bool)→ Bool)
    (hsound : ∀ u v,known u=some v → P.val u=v)
    (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r)
    (hflags : ∀ e∈r.edges,known e.1=none →
      close e.1=closeFlags P.val (flipPort x) e.1)
    (suffix : List (C×Bool)) :
    readSeededCycle known close x (P.val x) (r.targets++suffix)=
      some (r.edges,suffix) :=
  writeWalk_replay_of_local_flags P.val flipPort known close hsound x
    (Fintype.card C) (step P x) r hw hflags suffix

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

end
