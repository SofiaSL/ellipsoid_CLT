import graph.vertical.initial.alternating_cycle_geometry
import graph.vertical.initial.cycle.dictionary_update

/-!
# Cycle writer

This module collects the following parts, each in its own section:

- `alternating_cycle`: Finite seeded alternating cycles
- `cycle_writer`: An actual seeded physical-cycle writer with c-2 target addresses
-/

/-! ## `alternating_cycle` -/

section

/-! # Finite seeded alternating cycles

A seed determines an oriented list of ports, indexed by the genuine minimal
period of Q after P. Its physical nodes are distinct, exhaust the physical
mate component, and cover both ports after literal reversal. No component
of size one is excluded, and no orientation address is supplied separately.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

variable {C : Type*}

noncomputable def cycleLength (P : PlainMatching (C × Bool)) (x : C × Bool) : ℕ :=
  Function.minimalPeriod (step P) x

noncomputable def cyclePort (P : PlainMatching (C × Bool)) (x : C × Bool)
    (i : Fin (cycleLength P x)) : C × Bool := (step P)^[i.val] x

theorem cycleLength_pos [Finite C] (P : PlainMatching (C × Bool)) (x : C × Bool) :
    0< cycleLength P x :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((step P).injective.mem_periodicPts x)

@[simp] theorem iterate_cycleLength (P : PlainMatching (C × Bool)) (x : C × Bool) :
    (step P)^[cycleLength P x] x=x := Function.iterate_minimalPeriod

theorem cyclePort_sameCycle (P : PlainMatching (C × Bool)) (x : C × Bool)
    (i : Fin (cycleLength P x)) : (step P).SameCycle x (cyclePort P x i) := by
  have h : (step P).SameCycle x (((step P)^i.val) x) :=
    Equiv.Perm.SameCycle.rfl.pow_right
  simpa only [Equiv.Perm.coe_pow,cyclePort] using h

/-- The oriented seeded cycle visits each physical node at most once. -/
theorem cyclePort_fst_injective [Finite C] (P : PlainMatching (C × Bool))
    (x : C × Bool) : Function.Injective (fun i => (cyclePort P x i).1) := by
  intro i j hij
  have hc := (cyclePort_sameCycle P x i).symm.trans (cyclePort_sameCycle P x j)
  have hp := sameCycle_fst_injective P hc hij
  apply Fin.ext
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp hp

theorem cyclePort_injective [Finite C] (P : PlainMatching (C × Bool))
    (x : C × Bool) : Function.Injective (cyclePort P x) := by
  intro i j h
  exact cyclePort_fst_injective P x (congrArg Prod.fst h)

@[simp] theorem cyclePort_zero [Finite C] (P : PlainMatching (C × Bool))
    (x : C × Bool) : cyclePort P x ⟨0,cycleLength_pos P x⟩=x := rfl

noncomputable def cycleNext [Finite C] (P : PlainMatching (C × Bool))
    (x : C × Bool) (i : Fin (cycleLength P x)) : Fin (cycleLength P x) :=
  ⟨(i.val+1)%cycleLength P x,Nat.mod_lt _ (cycleLength_pos P x)⟩

@[simp] theorem cyclePort_next [Finite C] (P : PlainMatching (C × Bool))
    (x : C × Bool) (i : Fin (cycleLength P x)) :
    cyclePort P x (cycleNext P x i)=step P (cyclePort P x i) := by
  change (step P)^[(i.val+1)%Function.minimalPeriod (step P) x] x=
    step P ((step P)^[i.val] x)
  rw [Function.iterate_mod_minimalPeriod_eq,Function.iterate_succ_apply']

/-- The mate of each outgoing port is the other port at the next physical
node, including the closing step. -/
theorem cyclePort_mate [Finite C] (P : PlainMatching (C × Bool))
    (x : C × Bool) (i : Fin (cycleLength P x)) :
    P.val (cyclePort P x i)=flipPort (cyclePort P x (cycleNext P x i)) := by
  rw [cyclePort_next,flipPort_step]

theorem mate_eq_closingTarget_iff (P : PlainMatching (C × Bool)) (x : C × Bool)
    (n : ℕ) : P.val ((step P)^[n] x)=flipPort x ↔ (step P)^[n+1] x=x := by
  constructor
  · intro h
    rw [Function.iterate_succ_apply',step_apply,h,flipPort_flipPort]
  · intro h
    apply flipPort.injective
    change step P ((step P)^[n] x)=flipPort (flipPort x)
    rw [flipPort_flipPort,←Function.iterate_succ_apply' (step P) n x]
    exact h

/-- On the last step, the closing mate is the opposite original seed port. -/
theorem mate_before_close (P : PlainMatching (C × Bool)) (x : C × Bool)
    (n : ℕ) (hn : n+1=cycleLength P x) :
    P.val ((step P)^[n] x)=flipPort x := by
  apply (mate_eq_closingTarget_iff P x n).mpr
  rw [hn,iterate_cycleLength]

/-- The opposite seed cannot be used as a closing mate too early. -/
theorem mate_ne_closingTarget_before_length (P : PlainMatching (C × Bool))
    (x : C × Bool) (n : ℕ) (hn : n+1< cycleLength P x) :
    P.val ((step P)^[n] x)≠flipPort x := by
  intro h
  have hh := (mate_eq_closingTarget_iff P x n).mp h
  have hn0 : 0< cycleLength P x := Nat.zero_lt_of_lt hn
  have heq : n+1=0 :=
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hn hn0).mp hh
  omega

/-- Every physical node in the actual mate component occurs in the seeded
oriented cycle. The index is unique by physical-node injectivity. -/
theorem cyclePort_covers_node [Finite C] (P : PlainMatching (C × Bool))
    (x : C × Bool) (c : C) (hc : (mateNodeSetoid P).r x.1 c) :
    ∃ i : Fin (cycleLength P x),(cyclePort P x i).1=c := by
  have h := (mateNodeSetoid_iff_sameCycle_or_flip P x (c,false)).mp hc
  rcases h with h | h <;> obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
  · refine ⟨⟨n%cycleLength P x,Nat.mod_lt _ (cycleLength_pos P x)⟩,?_⟩
    have hi : (step P)^[n] x=(c,false) := by
      simpa only [Equiv.Perm.coe_pow] using hn
    change ((step P)^[n%Function.minimalPeriod (step P) x] x).1=c
    rw [Function.iterate_mod_minimalPeriod_eq,hi]
  · refine ⟨⟨n%cycleLength P x,Nat.mod_lt _ (cycleLength_pos P x)⟩,?_⟩
    have hi : (step P)^[n] x=flipPort (c,false) := by
      simpa only [Equiv.Perm.coe_pow] using hn
    change ((step P)^[n%Function.minimalPeriod (step P) x] x).1=c
    rw [Function.iterate_mod_minimalPeriod_eq,hi,flipPort_fst]

private theorem eq_or_eq_flip_of_fst_eq {x y : C × Bool} (h : x.1=y.1) :
    x=y ∨ x=flipPort y := by
  rcases x with ⟨a,u⟩
  rcases y with ⟨b,v⟩
  dsimp only at h
  subst b
  cases u <;> cases v <;> simp [flipPort]

/-- Both ports of every physical node in the component are recovered by
one cycle visit and its literal within-node flip. -/
theorem cyclePort_covers_both_ports [Finite C] (P : PlainMatching (C × Bool))
    (x y : C × Bool) (h : (mateNodeSetoid P).r x.1 y.1) :
    ∃ i : Fin (cycleLength P x),y=cyclePort P x i ∨ y=flipPort (cyclePort P x i) := by
  obtain ⟨i,hi⟩ := cyclePort_covers_node P x y.1 h
  exact ⟨i,eq_or_eq_flip_of_fst_eq hi.symm⟩

/-- This is a genuine finite enumeration of the physical mate component,
not a supplied list of all its vertices. -/
noncomputable def cycleNodeEquiv [Finite C] (P : PlainMatching (C × Bool))
    (x : C × Bool) :
    Fin (cycleLength P x)≃{c : C // (mateNodeSetoid P).r x.1 c} :=
  Equiv.ofBijective
    (fun i => ⟨(cyclePort P x i).1,
      (mateNodeSetoid_iff_sameCycle_or_flip P x (cyclePort P x i)).mpr
        (Or.inl (cyclePort_sameCycle P x i))⟩)
    ⟨fun i j h => cyclePort_fst_injective P x (congrArg Subtype.val h),
      fun c => by
        obtain ⟨i,hi⟩ := cyclePort_covers_node P x c.val c.property
        exact ⟨i,Subtype.ext hi⟩⟩

theorem cycleLength_eq_component_card [Finite C] (P : PlainMatching (C × Bool))
    (x : C × Bool) :
    cycleLength P x=Nat.card {c : C // (mateNodeSetoid P).r x.1 c} := by
  simpa only [Nat.card_fin] using Nat.card_congr (cycleNodeEquiv P x)

theorem cycleLength_le_card [Fintype C] (P : PlainMatching (C × Bool)) (x : C × Bool) :
    cycleLength P x≤ Fintype.card C := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective (fun i => (cyclePort P x i).1) (cyclePort_fst_injective P x)

/-- A physical self-loop has length one; it is allowed by all preceding
enumeration and mate formulas. -/
theorem cycleLength_eq_one_iff (P : PlainMatching (C × Bool)) (x : C × Bool) :
    cycleLength P x=1 ↔ P.val x=flipPort x := by
  rw [cycleLength,Function.minimalPeriod_eq_one_iff_isFixedPt]
  change step P x=x ↔ P.val x=flipPort x
  constructor
  · intro h
    simpa only [flipPort_step] using congrArg flipPort h
  · intro h
    rw [step_apply,h,flipPort_flipPort]

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

end

/-! ## `cycle_writer` -/

section

/-! # An actual seeded physical-cycle writer with c-2 target addresses

The seed mate is already known. The reader's fuel is the COMMON physical
node count, not an unknown cycle length. Every actual cycle terminates,
its closing edge consumes no address, and replay preserves any suffix of
the global target stream. One-node loops are included.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle
open CycleWalk

section
variable {C : Type} [Fintype C] [DecidableEq C]

def writeSeededCycle (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) : Option (Record (C×Bool)) :=
  writeWalk P.val flipPort known x (Fintype.card C) (step P x)

/-- This reader knows only the fixed port flip, common dictionary/flags,
seed and seed target. It never queries P or its actual cycle length. -/
def readSeededCycle (known : (C×Bool)→ Option (C×Bool))
    (close : (C×Bool)→ Bool) (x seedTarget : C×Bool) (tape : List (C×Bool)) :
    Option (List ((C×Bool)×(C×Bool))×List (C×Bool)) :=
  readWalk flipPort known close x (Fintype.card C) (flipPort seedTarget) tape

omit [Fintype C] [DecidableEq C] in
private theorem advance_eq_step (P : PlainMatching (C×Bool)) :
    advance P.val flipPort=step P := by
  funext u
  rfl

/-- The known seed edge is excluded from the writer's queries. The actual
remaining first return therefore contains exactly c-1 edges. -/
theorem writeSeededCycle_exists (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) :
    ∃ r : Record (C×Bool),writeSeededCycle P known x=some r ∧
      r.edges.length=cycleLength P x-1 ∧ r.targets.length≤ cycleLength P x-2 := by
  have hpos := cycleLength_pos P x
  have hreturn : (advance P.val flipPort)^[cycleLength P x-1] (step P x)=x := by
    rw [advance_eq_step,←Function.iterate_succ_apply]
    have hn : (cycleLength P x-1).succ=cycleLength P x := by omega
    rw [hn,iterate_cycleLength]
  have hbefore : ∀ j< cycleLength P x-1,
      (advance P.val flipPort)^[j] (step P x)≠x := by
    intro j hj h
    rw [advance_eq_step,←Function.iterate_succ_apply] at h
    have hlt : j+1< Function.minimalPeriod (step P) x := by
      change j+1< cycleLength P x
      omega
    have hzero : 0< Function.minimalPeriod (step P) x := hpos
    have he : j+1=0 :=
      (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hlt hzero).mp h
    omega
  obtain ⟨r,hr,hlen⟩ := writeWalk_first_return P.val flipPort known x
    (cycleLength P x-1) (step P x) hreturn hbefore
  have hle : cycleLength P x-1≤ Fintype.card C := (Nat.sub_le _ _).trans (cycleLength_le_card P x)
  have hf := writeWalk_more_fuel P.val flipPort known x (cycleLength P x-1)
    (step P x) r hr (Fintype.card C-(cycleLength P x-1))
  have hw : writeSeededCycle P known x=some r := by
    simpa only [writeSeededCycle,Nat.add_sub_of_le hle] using hf
  refine ⟨r,hw,hlen,?_⟩
  have ht := writeWalk_targets_le_edges_sub_one P.val flipPort known
    (fun u => flipPort_flipPort u) x (Fintype.card C) (step P x) r hw
  rw [hlen] at ht
  simpa only [Nat.sub_sub] using ht

/-- The actual finite writer always replays the complete recorded edge
list through the shared global stream, preserving its untouched suffix. -/
theorem writeSeededCycle_replay (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool))
    (hsound : ∀ u v,known u=some v → P.val u=v)
    (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r) (suffix : List (C×Bool)) :
    readSeededCycle known (closeFlags P.val (flipPort x)) x (P.val x)
      (r.targets++suffix)=some (r.edges,suffix) :=
  writeWalk_replay P.val flipPort known hsound x (Fintype.card C) (step P x) r hw suffix

/-- Every recorded query and its reconstructed target are genuine mates. -/
theorem writeSeededCycle_edges_actual (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r) : ∀ e∈r.edges,e.2=P.val e.1 :=
  writeWalk_edges_actual P.val flipPort known x (Fintype.card C) (step P x) r hw

/-- The target-cost bound counts the actual writer output; it is not an
assumed code cardinality or a supplied reconstruction theorem. -/
theorem writeSeededCycle_target_length_le (P : PlainMatching (C×Bool))
    (known : (C×Bool)→ Option (C×Bool)) (x : C×Bool) (r : Record (C×Bool))
    (hw : writeSeededCycle P known x=some r) :
    r.targets.length≤ cycleLength P x-2 := by
  obtain ⟨s,hs,_,ht⟩ := writeSeededCycle_exists P known x
  have he : r=s := Option.some.inj (hw.symm.trans hs)
  simpa only [he] using ht

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

end
