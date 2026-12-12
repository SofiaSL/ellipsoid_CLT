import graph.vertical.initial.sparse_original_edges

/-!
# Dictionary update

This module collects the following parts, each in its own section:

- `walk_replay`: A finite original-slot cycle writer and deterministic replay
- `walk_bound`: Finite cycle walks terminate at first return and save the closing target
- `dictionary_update`: Concrete symmetric insertion into a partial mate dictionary
-/

/-! ## `walk_replay` -/

section

/-! # A finite original-slot cycle writer and deterministic replay

The static dictionary supplies already known original mates. At any other
input a close flag uses the fixed dangling port, or a new flag consumes one
original target address. The writer stores only the addresses; its edge
list is an output used to state and prove replay. Arbitrary suffixes are
preserved, so successive cycles can share one global address stream.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.CycleWalk

structure Record (A : Type) where
  edges : List (A×A)
  targets : List A

section
variable {A : Type} [DecidableEq A]

def targetRecord (P : A→ A) (known : A→ Option A) (closing u : A) : List A :=
  match known u with
  | some _ => []
  | none => if P u=closing then [] else [P u]

def readTarget (known : A→ Option A) (close : A→ Bool)
    (closing u : A) (tape : List A) : Option (A×List A) :=
  match known u with
  | some v => some (v,tape)
  | none => if close u then some (closing,tape) else
      match tape with
      | [] => none
      | v::rest => some (v,rest)

def closeFlags (P : A→ A) (closing : A) (u : A) : Bool := decide (P u=closing)

/-- A known mate or a close flag needs no new address. The actual new-target
case consumes exactly its own head and leaves every suffix unchanged. -/
theorem readTarget_targetRecord (P : A→ A) (known : A→ Option A)
    (hsound : ∀ u v,known u=some v → P u=v) (closing u : A) (suffix : List A) :
    readTarget known (closeFlags P closing) closing u
      (targetRecord P known closing u++suffix)=some (P u,suffix) := by
  cases hk : known u with
  | none =>
    by_cases hc : P u=closing
    · simp [readTarget,targetRecord,closeFlags,hk,hc]
    · simp [readTarget,targetRecord,closeFlags,hk,hc]
  | some v =>
    have hv := hsound u v hk
    simp [readTarget,targetRecord,hk,hv]

/-- The writer follows actual mates; its edge list is not part of the
compressed target stream. Fuel exhaustion before returning to the seed
is an explicit failure, rather than an assumed termination theorem. -/
def writeWalk (P other : A→ A) (known : A→ Option A) (seed : A) :
    ℕ→ A→ Option (Record A)
  | 0,u => if u=seed then some ⟨[],[]⟩ else none
  | n+1,u => if u=seed then some ⟨[],[]⟩ else do
      let r ← writeWalk P other known seed n (other (P u))
      pure ⟨(u,P u)::r.edges,targetRecord P known (other seed) u++r.targets⟩

/-- Replay uses the shared dictionary, finite flags and address tape only.
It does not inspect the original involution or an unknown quotient. -/
def readWalk (other : A→ A) (known : A→ Option A) (close : A→ Bool) (seed : A) :
    ℕ→ A→ List A→ Option (List (A×A)×List A)
  | 0,u,tape => if u=seed then some ([],tape) else none
  | n+1,u,tape => if u=seed then some ([],tape) else do
      let v ← readTarget known close (other seed) u tape
      let rest ← readWalk other known close seed n (other v.1) v.2
      pure ((u,v.1)::rest.1,rest.2)

/-- Every actual terminating write replays faithfully through an arbitrary
remaining address stream. No cycle coverage or cardinal bound is supplied
as a hypothesis: finite termination is exactly the successful writer result. -/
theorem writeWalk_replay (P other : A→ A) (known : A→ Option A)
    (hsound : ∀ u v,known u=some v → P u=v) (seed : A)
    (n : ℕ) (u : A) (r : Record A)
    (hw : writeWalk P other known seed n u=some r) (suffix : List A) :
    readWalk other known (closeFlags P (other seed)) seed n u
      (r.targets++suffix)=some (r.edges,suffix) := by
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
        have he : r=⟨(u,P u)::s.edges,targetRecord P known (other seed) u++s.targets⟩ := by
          simpa [writeWalk,hu,hr] using hw.symm
        cases he
        simp only [List.append_assoc]
        rw [readWalk,ite_eq_right hu,
          readTarget_targetRecord P known hsound (other seed) u (s.targets++suffix)]
        change (readWalk other known (closeFlags P (other seed)) seed n
          (other (P u)) (s.targets++suffix)).bind
            (fun rest => some ((u,P u)::rest.1,rest.2))=
              some ((u,P u)::s.edges,suffix)
        rw [ih (other (P u)) s hr]
        rfl

/-- The reconstructed list contains genuine ORIGINAL mate edges. -/
theorem writeWalk_edges_actual (P other : A→ A) (known : A→ Option A)
    (seed : A) (n : ℕ) (u : A) (r : Record A)
    (hw : writeWalk P other known seed n u=some r) :
    ∀ e∈r.edges,e.2=P e.1 := by
  induction n generalizing u r with
  | zero =>
    by_cases hu : u=seed
    · simp only [writeWalk,hu,ite_true,Option.some.injEq] at hw
      cases hw
      simp
    · simp [writeWalk,hu] at hw
  | succ n ih =>
    by_cases hu : u=seed
    · simp only [writeWalk,hu,ite_true,Option.some.injEq] at hw
      cases hw
      simp
    · cases hr : writeWalk P other known seed n (other (P u)) with
      | none => simp [writeWalk,hu,hr] at hw
      | some s =>
        have he : r=⟨(u,P u)::s.edges,targetRecord P known (other seed) u++s.targets⟩ := by
          simpa [writeWalk,hu,hr] using hw.symm
        cases he
        intro e he
        rcases List.mem_cons.mp he with he | he
        · cases he
          rfl
        · exact ih _ s hr e he

/-- One edge query writes at most one global target address. -/
theorem targetRecord_length_le_one (P : A→ A) (known : A→ Option A)
    (closing u : A) : (targetRecord P known closing u).length≤1 := by
  cases hk : known u <;> simp [targetRecord,hk]
  split <;> simp

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.CycleWalk

end

/-! ## `walk_bound` -/

section

/-! # Finite cycle walks terminate at first return and save the closing target

These are properties of the actual writer, not assumptions on a decoder.
The final edge of a nonempty closed walk uses the fixed dangling port and
therefore contributes no new target address. This is the local saving
needed after a known seed edge has already introduced two circle nodes.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.CycleWalk
section
variable {A : Type} [DecidableEq A]

def advance (P other : A→ A) : A→ A := fun u => other (P u)

@[simp] theorem writeWalk_seed (P other : A→ A) (known : A→ Option A)
    (seed : A) (n : ℕ) : writeWalk P other known seed n seed=some ⟨[],[]⟩ := by
  cases n <;> simp [writeWalk]

/-- A first return of length n gives a successful finite writer with
exactly n reconstructed edges; no extra stopping/length oracle is stored. -/
theorem writeWalk_first_return (P other : A→ A) (known : A→ Option A)
    (seed : A) (n : ℕ) (u : A)
    (hreturn : (advance P other)^[n] u=seed)
    (hbefore : ∀ j< n,(advance P other)^[j] u≠seed) :
    ∃ r : Record A,writeWalk P other known seed n u=some r ∧ r.edges.length=n := by
  induction n generalizing u with
  | zero =>
    have hu : u=seed := by simpa using hreturn
    subst u
    exact ⟨⟨[],[]⟩,by simp,rfl⟩
  | succ n ih =>
    have hu : u≠seed := by simpa using hbefore 0 (by omega)
    have hr : (advance P other)^[n] (other (P u))=seed := by
      simpa only [Function.iterate_succ_apply,advance] using hreturn
    have hb : ∀ j< n,(advance P other)^[j] (other (P u))≠seed := by
      intro j hj
      simpa only [Function.iterate_succ_apply,advance] using hbefore (j+1) (by omega)
    obtain ⟨s,hs,hlen⟩ := ih (other (P u)) hr hb
    refine ⟨⟨(u,P u)::s.edges,targetRecord P known (other seed) u++s.targets⟩,?_,?_⟩
    · simp [writeWalk,hu,hs]
    · simp [hlen]

/-- Giving a successful writer additional fuel does not change its record.
All fuel beyond the actual return is ignored. -/
theorem writeWalk_more_fuel (P other : A→ A) (known : A→ Option A)
    (seed : A) (n : ℕ) (u : A) (r : Record A)
    (hw : writeWalk P other known seed n u=some r) (extra : ℕ) :
    writeWalk P other known seed (n+extra) u=some r := by
  induction n generalizing u r with
  | zero =>
    by_cases hu : u=seed
    · have he : r=⟨[],[]⟩ := by simpa [writeWalk,hu] using hw.symm
      cases he
      subst u
      simp
    · simp [writeWalk,hu] at hw
  | succ n ih =>
    by_cases hu : u=seed
    · have he : r=⟨[],[]⟩ := by simpa [writeWalk,hu] using hw.symm
      cases he
      subst u
      simp
    · cases hs : writeWalk P other known seed n (other (P u)) with
      | none => simp [writeWalk,hu,hs] at hw
      | some s =>
        have he : r=⟨(u,P u)::s.edges,targetRecord P known (other seed) u++s.targets⟩ := by
          simpa [writeWalk,hu,hs] using hw.symm
        cases he
        have hi := ih (other (P u)) s hs
        simpa only [Nat.succ_add] using
          (show writeWalk P other known seed (n+extra+1) u=
            some ⟨(u,P u)::s.edges,targetRecord P known (other seed) u++s.targets⟩ by
              simp [writeWalk,hu,hi])

/-- The final edge closes to other(seed), so its target is never stored.
The dictionary may know additional edges; these only reduce target cost. -/
theorem writeWalk_targets_lt_edges (P other : A→ A) (known : A→ Option A)
    (hother : Function.Involutive other) (seed : A) (n : ℕ) (u : A)
    (r : Record A) (hw : writeWalk P other known seed n u=some r) (hu : u≠seed) :
    r.targets.length+1≤ r.edges.length := by
  induction n generalizing u r with
  | zero => simp [writeWalk,hu] at hw
  | succ n ih =>
    cases hs : writeWalk P other known seed n (other (P u)) with
    | none => simp [writeWalk,hu,hs] at hw
    | some s =>
      have he : r=⟨(u,P u)::s.edges,targetRecord P known (other seed) u++s.targets⟩ := by
        simpa [writeWalk,hu,hs] using hw.symm
      cases he
      by_cases hn : other (P u)=seed
      · have hstop : s=⟨[],[]⟩ := by
          simpa only [hn,writeWalk_seed,Option.some.injEq] using hs.symm
        cases hstop
        have hc : P u=other seed := (hother (P u)).symm.trans (congrArg other hn)
        cases hk : known u <;> simp [targetRecord,hk,hc]
      · have hi := ih (other (P u)) s hs hn
        have ht := targetRecord_length_le_one P known (other seed) u
        simp only [List.length_append,List.length_cons]
        omega

/-- The subtraction form also handles a zero-edge closed walk. -/
theorem writeWalk_targets_le_edges_sub_one (P other : A→ A) (known : A→ Option A)
    (hother : Function.Involutive other) (seed : A) (n : ℕ) (u : A)
    (r : Record A) (hw : writeWalk P other known seed n u=some r) :
    r.targets.length≤ r.edges.length-1 := by
  by_cases hu : u=seed
  · have he : r=⟨[],[]⟩ := by simpa only [hu,writeWalk_seed,Option.some.injEq] using hw.symm
    cases he
    simp
  · have h := writeWalk_targets_lt_edges P other known hother seed n u r hw hu
    omega

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.CycleWalk

end

/-! ## `dictionary_update` -/

section

/-! # Concrete symmetric insertion into a partial mate dictionary

The update inspects only the old dictionary and reconstructed edges. Actual
matching hypotheses certify soundness and preservation; they are not inputs
to the computed update. Every inserted source and target has a known mate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.CycleDictionary

variable {A B : Type*}

/-- Every defined entry is the actual mate. -/
def Sound (P : A→ A) (D : A→ Option A) : Prop := ∀ u v,D u=some v → P u=v

def Extends (D E : A→ Option A) : Prop := ∀ u v,D u=some v → E u=some v

def Symmetric (D : A→ Option A) : Prop := ∀ u v,D u=some v → D v=some u

section
variable [DecidableEq A]

/-- Insert both directions of one reconstructed edge. -/
def putEdge (D : A→ Option A) (e : A×A) : A→ Option A := fun u =>
  if u=e.1 then some e.2 else if u=e.2 then some e.1 else D u

/-- A left fold of concrete symmetric insertions. -/
def putEdges (D : A→ Option A) : List (A×A)→ A→ Option A
  | [] => D
  | e::es => putEdges (putEdge D e) es

@[simp] theorem putEdge_source (D : A→ Option A) (e : A×A) :
    putEdge D e e.1=some e.2 := by simp [putEdge]

@[simp] theorem putEdge_target (D : A→ Option A) (e : A×A) :
    putEdge D e e.2=some e.1 := by
  by_cases h : e.1=e.2 <;> simp [putEdge,h]

theorem putEdge_sound (P : A→ A) (hinv : Function.Involutive P)
    (D : A→ Option A) (e : A×A) (hs : Sound P D) (he : P e.1=e.2) :
    Sound P (putEdge D e) := by
  have hr : P e.2=e.1 := by rw [←he];exact hinv e.1
  intro u v hv
  by_cases h1 : u=e.1
  · subst u
    have hh : e.2=v := Option.some.inj (by simpa only [putEdge_source] using hv)
    exact he.trans hh
  · by_cases h2 : u=e.2
    · subst u
      have hh : e.1=v := Option.some.inj (by simpa only [putEdge_target] using hv)
      exact hr.trans hh
    · exact hs u v (by simpa only [putEdge,ite_eq_right h1,ite_eq_right h2] using hv)

theorem putEdge_extends (P : A→ A) (hinv : Function.Involutive P)
    (D : A→ Option A) (e : A×A) (hs : Sound P D) (he : P e.1=e.2) :
    Extends D (putEdge D e) := by
  have hr : P e.2=e.1 := by rw [←he];exact hinv e.1
  intro u v hv
  have hp := hs u v hv
  by_cases h1 : u=e.1
  · subst u
    rw [putEdge_source]
    exact congrArg some (he.symm.trans hp)
  · by_cases h2 : u=e.2
    · subst u
      rw [putEdge_target]
      exact congrArg some (hr.symm.trans hp)
    · simpa only [putEdge,ite_eq_right h1,ite_eq_right h2] using hv

theorem putEdge_symmetric (P : A→ A) (hinv : Function.Involutive P)
    (D : A→ Option A) (e : A×A) (hs : Sound P D) (hd : Symmetric D)
    (he : P e.1=e.2) : Symmetric (putEdge D e) := by
  intro u v hv
  by_cases h1 : u=e.1
  · subst u
    have hh : e.2=v := Option.some.inj (by simpa only [putEdge_source] using hv)
    subst v
    exact putEdge_target D e
  · by_cases h2 : u=e.2
    · subst u
      have hh : e.1=v := Option.some.inj (by simpa only [putEdge_target] using hv)
      subst v
      exact putEdge_source D e
    · have ho : D u=some v := by simpa only [putEdge,ite_eq_right h1,ite_eq_right h2] using hv
      exact putEdge_extends P hinv D e hs he v u (hd u v ho)

theorem putEdges_sound (P : A→ A) (hinv : Function.Involutive P)
    (D : A→ Option A) (edges : List (A×A)) (hs : Sound P D)
    (he : ∀ e∈edges,P e.1=e.2) : Sound P (putEdges D edges) := by
  induction edges generalizing D with
  | nil => exact hs
  | cons e es ih =>
    exact ih (putEdge D e) (putEdge_sound P hinv D e hs (he e (List.mem_cons_self)))
      (fun f hf => he f (List.mem_cons_of_mem e hf))

theorem putEdges_extends (P : A→ A) (hinv : Function.Involutive P)
    (D : A→ Option A) (edges : List (A×A)) (hs : Sound P D)
    (he : ∀ e∈edges,P e.1=e.2) : Extends D (putEdges D edges) := by
  induction edges generalizing D with
  | nil => exact fun _ _ h => h
  | cons e es ih =>
    have hhead := he e (List.mem_cons_self)
    have hsound := putEdge_sound P hinv D e hs hhead
    have htail := ih (putEdge D e) hsound (fun f hf => he f (List.mem_cons_of_mem e hf))
    exact fun u v hu => htail u v (putEdge_extends P hinv D e hs hhead u v hu)

theorem putEdges_symmetric (P : A→ A) (hinv : Function.Involutive P)
    (D : A→ Option A) (edges : List (A×A)) (hs : Sound P D) (hd : Symmetric D)
    (he : ∀ e∈edges,P e.1=e.2) : Symmetric (putEdges D edges) := by
  induction edges generalizing D with
  | nil => exact hd
  | cons e es ih =>
    exact ih (putEdge D e) (putEdge_sound P hinv D e hs (he e (List.mem_cons_self)))
      (putEdge_symmetric P hinv D e hs hd (he e (List.mem_cons_self)))
      (fun f hf => he f (List.mem_cons_of_mem e hf))

/-- Later insertions cannot erase either end of an earlier actual edge. -/
theorem putEdges_endpoints (P : A→ A) (hinv : Function.Involutive P)
    (D : A→ Option A) (edges : List (A×A)) (hs : Sound P D)
    (he : ∀ e∈edges,P e.1=e.2) :
    ∀ e∈edges,putEdges D edges e.1=some e.2 ∧ putEdges D edges e.2=some e.1 := by
  induction edges generalizing D with
  | nil => simp
  | cons f fs ih =>
    have hhead := he f (List.mem_cons_self)
    have hsound := putEdge_sound P hinv D f hs hhead
    have hrest : ∀ e∈fs,P e.1=e.2 := fun e he' => he e (List.mem_cons_of_mem f he')
    intro e hem
    rcases List.mem_cons.mp hem with hef | hef
    · subst e
      have ht := putEdges_extends P hinv (putEdge D f) fs hsound hrest
      exact ⟨ht _ _ (putEdge_source D f),ht _ _ (putEdge_target D f)⟩
    · exact ih (putEdge D f) hsound hrest e hef

theorem putEdges_source (P : A→ A) (hinv : Function.Involutive P)
    (D : A→ Option A) (edges : List (A×A)) (hs : Sound P D)
    (he : ∀ e∈edges,P e.1=e.2) (e : A×A) (hem : e∈edges) :
    putEdges D edges e.1=some e.2 := (putEdges_endpoints P hinv D edges hs he e hem).1

theorem putEdges_target (P : A→ A) (hinv : Function.Involutive P)
    (D : A→ Option A) (edges : List (A×A)) (hs : Sound P D)
    (he : ∀ e∈edges,P e.1=e.2) (e : A×A) (hem : e∈edges) :
    putEdges D edges e.2=some e.1 := (putEdges_endpoints P hinv D edges hs he e hem).2

/-- Synchronization uses only common reader inputs, not matching equality. -/
theorem putEdges_eq_of_inputs_eq {D E : A→ Option A} {es fs : List (A×A)}
    (hD : D=E) (he : es=fs) : putEdges D es=putEdges E fs := by
  cases hD
  cases he
  rfl

end

section
variable [DecidableEq B]

/-- A finite physical footprint computed solely from reader edge endpoints. -/
def nodeEndpoints (node : A→ B) (edges : List (A×A)) : Finset B :=
  (edges.flatMap (fun e => [node e.1,node e.2])).toFinset

@[simp] theorem mem_nodeEndpoints (node : A→ B) (edges : List (A×A)) (b : B) :
    b∈nodeEndpoints node edges ↔ ∃ e∈edges,b=node e.1 ∨ b=node e.2 := by
  simp only [nodeEndpoints,List.mem_toFinset,List.mem_flatMap,List.mem_cons,
    List.not_mem_nil,or_false]

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.CycleDictionary

end
