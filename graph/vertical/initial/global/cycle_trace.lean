import graph.vertical.initial.cycle.tape_step_sync

/-! # Global compressed faithfulness from actual cycle traces

A trace records the writer's actual finite control flow for proof purposes.
Only the final per-port flags and concatenated target tape are compressed
inputs. Common frontier selection and local row-dictionary recovery let
one common reader synchronize successive steps, including tape boundaries.
The local dictionary recovery hypothesis is instantiated from actual row
packets and normal cells, not from a supplied global decoder or count.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle
open CycleWalk

inductive CycleTrace {C : Type} [Fintype C] [DecidableEq C]
    (P : PlainMatching (C×Bool))
    (known : Finset C→(C×Bool)→ Option (C×Bool))
    (nextSeed : Finset C→ Option (C×Bool)) :
    Finset C→ List (SeededBlock C)→ Finset C→ Prop
  | nil (Z : Finset C) : CycleTrace P known nextSeed Z [] Z
  | cons (Z : Finset C) (b : SeededBlock C) (bs : List (SeededBlock C)) (last : Finset C)
      (hknown : b.known=known Z) (hseed : nextSeed Z=some b.seed) (hw : b.Valid P)
      (tail : CycleTrace P known nextSeed
        (processedCycleUpdate Z b.seed (P.val b.seed) b.record) bs last) :
      CycleTrace P known nextSeed Z (b::bs) last

section
variable {C : Type} [Fintype C] [DecidableEq C]

/-- A common global tape and common flag table determine the whole matching
once the actual traces terminate. No cycle address counts are encoded. -/
theorem complete_cycle_traces_same_code
    (P V : PlainMatching (C×Bool))
    (knownP knownV : Finset C→(C×Bool)→ Option (C×Bool))
    (nextSeed : Finset C→ Option (C×Bool))
    (houtside : ∀ Z x,nextSeed Z=some x → x.1∉Z)
    (hsoundP : ∀ Z u v,knownP Z u=some v → P.val u=v)
    (hsoundV : ∀ Z u v,knownV Z u=some v → V.val u=v)
    (hseedKnownP : ∀ Z x,nextSeed Z=some x → knownP Z x=some (P.val x))
    (hlocal : ∀ Z,(∀ u : C×Bool,u.1∈Z → P.val u=V.val u) → knownP Z=knownV Z)
    (close : (C×Bool)→ Bool)
    (Z : Finset C) (bs cs : List (SeededBlock C)) (lastP lastV : Finset C)
    (hp : CycleTrace P knownP nextSeed Z bs lastP)
    (hv : CycleTrace V knownV nextSeed Z cs lastV)
    (hcompleteP : lastP=Finset.univ) (hcompleteV : lastV=Finset.univ)
    (hZ : ∀ u : C×Bool,u.1∈Z → P.val u=V.val u)
    (hflagsP : ∀ b∈bs,∀ e∈b.record.edges,b.known e.1=none →
      close e.1=closeFlags P.val (flipPort b.seed) e.1)
    (hflagsV : ∀ b∈cs,∀ e∈b.record.edges,b.known e.1=none →
      close e.1=closeFlags V.val (flipPort b.seed) e.1)
    (htape : totalBlockTargets bs=totalBlockTargets cs) :
    ∀ u : C×Bool,P.val u=V.val u := by
  induction bs generalizing Z cs lastP lastV with
  | nil =>
    cases hp
    intro u
    apply hZ u
    rw [hcompleteP]
    exact Finset.mem_univ _
  | cons b bs ih =>
    cases hp with
    | cons Z b bs lastP hd hs hw hrestP =>
      cases cs with
      | nil =>
        cases hv
        have hn := houtside Z b.seed hs
        exact (hn (by rw [hcompleteV];exact Finset.mem_univ _)).elim
      | cons c cs =>
        cases hv with
        | cons Z c cs lastV hcD hcS hcW hrestV =>
          have hdict := hlocal Z hZ
          have hdEq : b.known=c.known := hd.trans (hdict.trans hcD.symm)
          have hsc : b.seed=c.seed := Option.some.inj (hs.symm.trans hcS)
          have hwV : writeSeededCycle V b.known b.seed=some c.record := by
            rw [hdEq,hsc]
            exact hcW
          have hbP : ∀ u v,b.known u=some v → P.val u=v := by
            intro u v h
            apply hsoundP Z u v
            rw [←hd]
            exact h
          have hbV : ∀ u v,b.known u=some v → V.val u=v := by
            intro u v h
            apply hsoundV Z u v
            rw [←hdict,←hd]
            exact h
          have hseedEq : P.val b.seed=V.val b.seed := by
            have h := hseedKnownP Z b.seed hs
            have h' : knownV Z b.seed=some (P.val b.seed) := (congrFun hdict.symm b.seed).trans h
            exact (hsoundV Z b.seed (P.val b.seed) h').symm
          have hfP : ∀ e∈b.record.edges,b.known e.1=none →
              close e.1=closeFlags P.val (flipPort b.seed) e.1 :=
            hflagsP b List.mem_cons_self
          have hfV : ∀ e∈c.record.edges,b.known e.1=none →
              close e.1=closeFlags V.val (flipPort b.seed) e.1 := by
            intro e he hk
            have hk' : c.known e.1=none := by rw [←hdEq];exact hk
            simpa only [hsc] using hflagsV c List.mem_cons_self e he hk'
          have htp : b.record.targets++totalBlockTargets bs=
              c.record.targets++totalBlockTargets cs := by
            simpa only [totalBlockTargets,List.flatMap_cons] using htape
          have hstep := writeSeededCycle_common_tape_updates P V b.known close hbP hbV
            b.seed b.record c.record hw hwV hfP hfV hseedEq
            (totalBlockTargets bs) (totalBlockTargets cs) htp Z
          have hafter : processedCycleUpdate Z b.seed (P.val b.seed) b.record=
              processedCycleUpdate Z c.seed (V.val c.seed) c.record := by
            simpa only [hsc] using hstep.2.1
          have hrestV' : CycleTrace V knownV nextSeed
              (processedCycleUpdate Z b.seed (P.val b.seed) b.record) cs lastV := by
            rw [hafter]
            exact hrestV
          have hnew : ∀ u : C×Bool,
              u.1∈processedCycleUpdate Z b.seed (P.val b.seed) b.record → P.val u=V.val u := by
            intro u hu
            rcases Finset.mem_union.mp hu with hu|hu
            · exact hZ u hu
            · exact (hstep.2.2.2 u hu).symm
          apply ih (processedCycleUpdate Z b.seed (P.val b.seed) b.record) cs lastP lastV
            hrestP hrestV' hcompleteP hcompleteV hnew
          · intro a ha
            exact hflagsP a (List.mem_cons_of_mem _ ha)
          · intro a ha
            exact hflagsV a (List.mem_cons_of_mem _ ha)
          · exact hstep.1

end
end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle
