import graph.vertical.initial.source.row_pruning
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Alternating cycle geometry

This module collects the following parts, each in its own section:

- `matching_surgery`: Actual matching surgery for old-source pruning
- `alternating_cycle_geometry`: Alternating geometry of a matching on two-port physical nodes
-/

/-! ## `matching_surgery` -/

section

/-! # Actual matching surgery for old-source pruning

A fixed old-row pair is isolated by one explicit swap conjugation. The
remaining plain matching and the original entering partner recover every
original mate. Circle coordinates and Hermite colors are not asserted to
survive this surgery; the original colored pairing is recovered exactly.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton
open InitialWrapHermite InitialWrapSurvival HorizontalSpaceSupport

abbrev PlainMatching (α : Type*) := Wick.Pairing (id : α → α)

variable {α I L : Type*}

/-- Forget only the color predicate, retaining the exact mate permutation. -/
def forgetColors {color : α → I} (P : Wick.Pairing color) : PlainMatching α :=
  ⟨P.val,P.property.1,fun x hx => P.property.2 x (congrArg color hx)⟩

theorem forgetColors_injective {color : α → I} : Function.Injective (@forgetColors α I color) := by
  intro P Q h
  apply Subtype.ext
  exact congrArg (fun R : PlainMatching α => R.val) h

/-- Swap conjugation preserves a plain matching without preserving its old
Hermite factor colors. -/
noncomputable def swapConjugate (P : PlainMatching α) (a b : α) : PlainMatching α := by
  classical
  let S := Equiv.swap a b
  refine ⟨(S.trans P.val).trans S,?_,?_⟩
  · intro x
    change S (P.val (S (S (P.val (S x)))))=x
    rw [Equiv.swap_apply_self,P.property.1,Equiv.swap_apply_self]
  · intro x
    change S (P.val (S x)) ≠ x
    intro h
    apply P.property.2 (S x)
    have hh := congrArg S h
    simpa only [S,Equiv.swap_apply_self,id_eq] using hh

@[simp] theorem swapConjugate_apply (P : PlainMatching α) (a b x : α) :
    (swapConjugate P a b).val x=Equiv.swap a b (P.val (Equiv.swap a b x)) := rfl

theorem swapConjugate_twice (P : PlainMatching α) (a b : α) :
    swapConjugate (swapConjugate P a b) a b=P := by
  apply Wick.Pairing.ext
  intro x
  simp only [swapConjugate_apply,Equiv.swap_apply_self]

/-- The actual original partner chooses the sole conjugating swap. -/
noncomputable def isolatePair (P : PlainMatching α) (x y : α) : PlainMatching α :=
  swapConjugate P y (P.val x)

theorem isolatePair_left (P : PlainMatching α) (x y : α) (hxy : x ≠ y) :
    (isolatePair P x y).val x=y := by
  have hx : x ≠ P.val x := (P.property.2 x).symm
  have hs : Equiv.swap y (P.val x) x=x := Equiv.swap_apply_of_ne_of_ne hxy hx
  change Equiv.swap y (P.val x) (P.val (Equiv.swap y (P.val x) x))=y
  rw [hs,Equiv.swap_apply_right]

theorem isolatePair_right (P : PlainMatching α) (x y : α) (hxy : x ≠ y) :
    (isolatePair P x y).val y=x := by
  have hl := isolatePair_left P x y hxy
  exact (congrArg (isolatePair P x y).val hl).symm.trans ((isolatePair P x y).property.1 x)

/-- Reuse the actual Wick deletion once the fixed pair has been isolated. -/
noncomputable def contractionRemainder (P : PlainMatching α) (x y : α) (hxy : x ≠ y) :
    Wick.Pairing (fun z : Wick.Remaining x y => (z : α)) :=
  Wick.remove (isolatePair P x y) (isolatePair_left P x y hxy)

private theorem reinsert_remove (P : PlainMatching α) (x y : α) (hxy : x ≠ y)
    (hP : P.val x=y) :
    Wick.insert (color := id) hxy.symm (Wick.remove P hP)=P := by
  apply Wick.Pairing.ext
  intro z
  have hPy : P.val y=x := by rw [←hP];exact P.property.1 x
  by_cases hx : z=x
  · subst z
    rw [Wick.insert_apply,Wick.insertMap_left]
    exact hP.symm
  by_cases hy : z=y
  · subst z
    rw [Wick.insert_apply,Wick.insertMap_right hxy]
    exact hPy.symm
  let w : Wick.Remaining x y := ⟨z,hx,hy⟩
  change (Wick.insert (color := id) hxy.symm (Wick.remove P hP)).val w=P.val w
  rw [Wick.insert_apply,Wick.insertMap_remaining,Wick.remove_apply_val]

/-- The reconstruction uses the recorded original partner, not a new
matching or a supplied reconstruction hypothesis. -/
noncomputable def restoreMatching (x y : α) (hxy : x ≠ y) (a : α)
    (R : Wick.Pairing (fun z : Wick.Remaining x y => (z : α))) : PlainMatching α :=
  swapConjugate (Wick.insert (color := id) hxy.symm R) y a

theorem restore_contraction (P : PlainMatching α) (x y : α) (hxy : x ≠ y) :
    restoreMatching x y hxy (P.val x) (contractionRemainder P x y hxy)=P := by
  change swapConjugate (Wick.insert (color := id) hxy.symm
    (Wick.remove (isolatePair P x y) (isolatePair_left P x y hxy))) y (P.val x)=P
  rw [reinsert_remove (isolatePair P x y) x y hxy (isolatePair_left P x y hxy)]
  exact swapConjugate_twice P y (P.val x)

/-- One original partner plus the contracted actual remainder is an
injective record of the entire original matching. -/
noncomputable def contractionRecord (x y : α) (hxy : x ≠ y) (P : PlainMatching α) :
    α × Wick.Pairing (fun z : Wick.Remaining x y => (z : α)) :=
  (P.val x,contractionRemainder P x y hxy)

theorem contractionRecord_injective (x y : α) (hxy : x ≠ y) :
    Function.Injective (contractionRecord x y hxy) := by
  intro P Q h
  have hp : P.val x=Q.val x := congrArg Prod.fst h
  have hr : contractionRemainder P x y hxy=contractionRemainder Q x y hxy := congrArg Prod.snd h
  calc
    P = restoreMatching x y hxy (P.val x) (contractionRemainder P x y hxy) :=
      (restore_contraction P x y hxy).symm
    _ = restoreMatching x y hxy (Q.val x) (contractionRemainder Q x y hxy) := by rw [hp,hr]
    _ = Q := restore_contraction Q x y hxy

/-- Labels constant on the fixed pair survive surgery if they were already
preserved by the original matching. This applies to sample classes only. -/
theorem isolatePair_preserves_label (P : PlainMatching α) (label : α → L)
    (hP : ∀ z,label (P.val z)=label z) (x y : α) (hxy : label y=label x) (z : α) :
    label ((isolatePair P x y).val z)=label z := by
  have hs (w : α) : label (Equiv.swap y (P.val x) w)=label w :=
    Equiv.apply_swap_eq_self (hxy.trans (hP x).symm) w
  change label (Equiv.swap y (P.val x) (P.val (Equiv.swap y (P.val x) z)))=label z
  rw [hs,hP,hs]

private theorem fourMate_involutive (s : FourSlot.Slot) : FourSlot.mate (FourSlot.mate s)=s := by
  rcases s with ⟨a,b⟩
  cases b <;> rfl

/-- Use exactly the fixed four-slot coordinates of source-row transport. -/
noncomputable def oldRowSwap (σ : FramedShape) (hσ : ProperHorizontalShape σ)
    (q : Fin σ.squares) (x : VerticalRootPairGramWick.SourceRowSlots σ q) : VerticalRootPairGramWick.SourceRowSlots σ q :=
  (sourceRowCoordinates σ hσ q).symm (FourSlot.mate (sourceRowCoordinates σ hσ q x))

theorem oldRowSwap_involutive (σ : FramedShape) (hσ : ProperHorizontalShape σ)
    (q : Fin σ.squares) (x : VerticalRootPairGramWick.SourceRowSlots σ q) : oldRowSwap σ hσ q (oldRowSwap σ hσ q x)=x := by
  simp only [oldRowSwap,Equiv.apply_symm_apply,fourMate_involutive,Equiv.symm_apply_apply]

theorem oldRowSwap_ne (σ : FramedShape) (hσ : ProperHorizontalShape σ)
    (q : Fin σ.squares) (x : VerticalRootPairGramWick.SourceRowSlots σ q) : oldRowSwap σ hσ q x ≠ x := by
  intro h
  apply FourSlot.mate_ne (sourceRowCoordinates σ hσ q x)
  simpa only [oldRowSwap,Equiv.apply_symm_apply] using congrArg (sourceRowCoordinates σ hσ q) h

noncomputable def oldRowMatching (σ : FramedShape) (hσ : ProperHorizontalShape σ)
    (q : Fin σ.squares) : PlainMatching (VerticalRootPairGramWick.SourceRowSlots σ q) :=
  ⟨⟨oldRowSwap σ hσ q,oldRowSwap σ hσ q,oldRowSwap_involutive σ hσ q,
    oldRowSwap_involutive σ hσ q⟩,oldRowSwap_involutive σ hσ q,oldRowSwap_ne σ hσ q⟩

abbrev FullSlots {K : ℕ} (τ : Fin K → FramedShape) := GlobalSlots (copyDegree τ (fun _ => 0))

noncomputable def oldRowQSlot {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q) : FullSlots τ :=
  sourceRowSlot τ (fun _ => 0) b q ((oldRowMatching (τ b) (hshape b) q).val x)

theorem oldRowQSlot_ne {K : ℕ} (τ : Fin K → FramedShape)
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q) : oldRowQSlot τ hshape b q x ≠ sourceRowSlot τ (fun _ => 0) b q x := by
  intro h
  exact oldRowSwap_ne (τ b) (hshape b) q x (sourceRowSlot_injective τ (fun _ => 0) b q h)

/-- The concrete contraction record acts on the original full-root pairing,
with the fixed Q partner in the same literal old source row. -/
noncomputable def oldRowContractionRecord {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (b : Fin K) (q : Fin (τ b).squares) (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q)
    (W : Pairing p (fun _ => 0)) :
    FullSlots τ × Wick.Pairing (fun z : Wick.Remaining
      (sourceRowSlot τ (fun _ => 0) b q x) (oldRowQSlot τ hshape b q x) => (z : FullSlots τ)) :=
  contractionRecord _ _ (oldRowQSlot_ne τ hshape b q x).symm (forgetColors W.val)

theorem oldRowContractionRecord_injective {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (hshape : ∀ b,ProperHorizontalShape (τ b))
    (b : Fin K) (q : Fin (τ b).squares) (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q) :
    Function.Injective (oldRowContractionRecord p hshape b q x) := by
  intro W V h
  apply Subtype.ext
  apply forgetColors_injective
  exact contractionRecord_injective _ _ (oldRowQSlot_ne τ hshape b q x).symm h

/-- The actual sample-class preservation survives fixed old-row surgery.
No corresponding claim is made for circle classes or Hermite colors. -/
theorem oldRow_isolatePair_preserves_sampleClass {K : ℕ} {τ : Fin K → FramedShape}
    (p : Pattern τ) (W : Pairing p (fun _ => 0))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : Fin K) (q : Fin (τ b).squares)
    (x : VerticalRootPairGramWick.SourceRowSlots (τ b) q) (z : FullSlots τ) :
    Quotient.mk p.square (factorRow τ ((isolatePair (forgetColors W.val)
      (sourceRowSlot τ (fun _ => 0) b q x) (oldRowQSlot τ hshape b q x)).val z).1)=
      Quotient.mk p.square (factorRow τ z.1) := by
  apply isolatePair_preserves_label (forgetColors W.val)
    (fun z : FullSlots τ => Quotient.mk p.square (factorRow τ z.1))
  · intro w
    exact congrArg Prod.fst (W.property w)
  · rfl

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton

end

/-! ## `alternating_cycle_geometry` -/

section

/-! # Alternating geometry of a matching on two-port physical nodes

The matching and the literal within-node flip are fixed-point-free
involutions. Their alternating step has two opposite oriented orbits on
one physical component. An oriented orbit cannot visit both ports of a
node. This includes a one-node loop, whose oriented orbit is a singleton.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

variable {C : Type*}

/-- The two literal ports of one physical node. -/
def flipPort : Equiv.Perm (C × Bool) where
  toFun x := (x.1,!x.2)
  invFun x := (x.1,!x.2)
  left_inv x := by cases x with | mk c b => cases b <;> rfl
  right_inv x := by cases x with | mk c b => cases b <;> rfl

@[simp] theorem flipPort_apply (x : C × Bool) : flipPort x=(x.1,!x.2) := rfl
@[simp] theorem flipPort_flipPort (x : C × Bool) : flipPort (flipPort x)=x :=
  flipPort.apply_symm_apply x
@[simp] theorem flipPort_fst (x : C × Bool) : (flipPort x).1=x.1 := rfl

theorem flipPort_ne (x : C × Bool) : flipPort x≠x := by
  intro h
  have hb := congrArg Prod.snd h
  cases x with | mk c b => cases b <;> simp_all

/-- Follow an actual mate, then the other port of its physical node. -/
def step (P : PlainMatching (C × Bool)) : Equiv.Perm (C × Bool) :=
  P.val.trans flipPort

@[simp] theorem step_apply (P : PlainMatching (C × Bool)) (x : C × Bool) :
    step P x=flipPort (P.val x) := rfl

@[simp] theorem flipPort_step (P : PlainMatching (C × Bool)) (x : C × Bool) :
    flipPort (step P x)=P.val x := flipPort_flipPort _

@[simp] theorem step_mate (P : PlainMatching (C × Bool)) (x : C × Bool) :
    step P (P.val x)=flipPort x := by
  change flipPort (P.val (P.val x))=flipPort x
  rw [P.property.1]

/-- Reversing an alternating walk at its next node returns to the
opposite original port. -/
theorem step_flipPort_step (P : PlainMatching (C × Bool)) (x : C × Bool) :
    step P (flipPort (step P x))=flipPort x := by
  rw [flipPort_step,step_mate]

/-- A walk reaching the opposite initial port would, according to its
parity, give a fixed point of the literal flip or of the actual matching. -/
theorem step_no_flip_iterate (P : PlainMatching (C × Bool)) (n : ℕ) :
    ∀ x : C × Bool,(step P)^[n] x≠flipPort x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    rcases n with _ | (_ | n)
    · exact flipPort_ne x hx.symm
    · have hp : P.val x=x := flipPort.injective hx
      exact P.property.2 x hp
    · apply ih n (by omega) (step P x)
      apply (step P).injective
      calc
        step P ((step P)^[n] (step P x)) =
            step P ((step P)^[n+1] x) :=
          congrArg (step P) (Function.iterate_succ_apply (step P) n x).symm
        _=(step P)^[n+2] x :=
          (Function.iterate_succ_apply' (step P) (n+1) x).symm
        _=flipPort x := hx
        _=step P (flipPort (step P x)) := (step_flipPort_step P x).symm

/-- Literal reversal conjugates the step to its inverse. -/
theorem flipPort_conj_step (P : PlainMatching (C × Bool)) :
    flipPort * step P * flipPort⁻¹=(step P)⁻¹ := by
  apply Equiv.ext
  intro x
  apply (step P).injective
  change step P (flipPort (step P (flipPort x)))=step P ((step P).symm x)
  rw [Equiv.apply_symm_apply]
  simpa only [flipPort_flipPort] using step_flipPort_step P (flipPort x)

theorem sameCycle_flipPort (P : PlainMatching (C × Bool))
    {x y : C × Bool} (h : (step P).SameCycle x y) :
    (step P).SameCycle (flipPort x) (flipPort y) := by
  have hc := Equiv.Perm.SameCycle.conj (g:=flipPort) h
  rw [flipPort_conj_step] at hc
  exact hc.of_inv

/-- The two oriented cycles on a physical matching component are disjoint. -/
theorem not_sameCycle_flip [Finite C] (P : PlainMatching (C × Bool))
    (x : C × Bool) : ¬(step P).SameCycle x (flipPort x) := by
  intro h
  obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
  exact step_no_flip_iterate P n x (by simpa only [Equiv.Perm.coe_pow] using hn)

/-- Two ports in one oriented cycle have the same physical node only
when they are the very same port. -/
theorem sameCycle_fst_injective [Finite C] (P : PlainMatching (C × Bool))
    {x y : C × Bool} (h : (step P).SameCycle x y) (hnode : x.1=y.1) : x=y := by
  rcases x with ⟨a,u⟩
  rcases y with ⟨b,v⟩
  dsimp only at hnode
  subst b
  by_cases huv : u=v
  · subst v
    rfl
  · have hy : (a,v)=flipPort (a,u) := by
      cases u <;> cases v <;> simp_all
    rw [hy] at h
    exact False.elim (not_sameCycle_flip P (a,u) h)

/-- The two oriented orbits together; this definition does not erase the
orientation of the supplied seed. -/
def PortComponent (P : PlainMatching (C × Bool)) (x y : C × Bool) : Prop :=
  (step P).SameCycle x y ∨ (step P).SameCycle x (flipPort y)

theorem PortComponent.refl (P : PlainMatching (C × Bool)) (x : C × Bool) :
    PortComponent P x x := Or.inl Equiv.Perm.SameCycle.rfl

theorem PortComponent.symm (P : PlainMatching (C × Bool))
    {x y : C × Bool} (h : PortComponent P x y) : PortComponent P y x := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by simpa only [flipPort_flipPort] using (sameCycle_flipPort P h).symm)

theorem PortComponent.trans (P : PlainMatching (C × Bool))
    {x y z : C × Bool} (hxy : PortComponent P x y) (hyz : PortComponent P y z) :
    PortComponent P x z := by
  rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
  · exact Or.inl (hxy.trans hyz)
  · exact Or.inr (hxy.trans hyz)
  · exact Or.inr (hxy.trans (sameCycle_flipPort P hyz))
  · exact Or.inl (hxy.trans (by simpa only [flipPort_flipPort] using sameCycle_flipPort P hyz))

theorem portComponent_of_fst_eq (P : PlainMatching (C × Bool))
    {x y : C × Bool} (h : x.1=y.1) : PortComponent P x y := by
  rcases x with ⟨a,u⟩
  rcases y with ⟨b,v⟩
  dsimp only at h
  subst b
  cases u <;> cases v <;>
    first | exact Or.inl Equiv.Perm.SameCycle.rfl | exact Or.inr Equiv.Perm.SameCycle.rfl

/-- A physical edge is the projection of one actual matching edge. -/
def MateNodeStep (P : PlainMatching (C × Bool)) (a b : C) : Prop :=
  ∃ u : Bool,(P.val (a,u)).1=b

def mateNodeSetoid (P : PlainMatching (C × Bool)) : Setoid C :=
  Relation.EqvGen.setoid (MateNodeStep P)

private def orbitNodeSetoid (P : PlainMatching (C × Bool)) : Setoid C where
  r a b := PortComponent P (a,false) (b,false)
  iseqv := ⟨fun _a => PortComponent.refl P _,
    fun h => PortComponent.symm P h,fun h h' => PortComponent.trans P h h'⟩

private theorem mateNodeSetoid_le_orbitNodeSetoid (P : PlainMatching (C × Bool)) :
    mateNodeSetoid P ≤ orbitNodeSetoid P := by
  apply Setoid.eqvGen_le
  intro a b h
  obtain ⟨u,hu⟩ := h
  have hstart : PortComponent P (a,false) (a,u) := portComponent_of_fst_eq P rfl
  have hmate : PortComponent P (a,u) (P.val (a,u)) := by
    apply Or.inr
    change (step P).SameCycle (a,u) (step P (a,u))
    exact Equiv.Perm.SameCycle.rfl.apply_right
  have hend : PortComponent P (P.val (a,u)) (b,false) := portComponent_of_fst_eq P hu
  exact PortComponent.trans P (PortComponent.trans P hstart hmate) hend

private theorem mateNodeSetoid_iterate (P : PlainMatching (C × Bool)) (x : C × Bool)
    (n : ℕ) : (mateNodeSetoid P).r x.1 ((step P)^[n] x).1 := by
  induction n with
  | zero => exact (mateNodeSetoid P).refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply (mateNodeSetoid P).trans ih
    apply Relation.EqvGen.rel
    exact ⟨((step P)^[n] x).2,rfl⟩

/-- The physical mate component is exactly one oriented cycle together
with its literal reversal. No marks or extra quotient relations are added. -/
theorem mateNodeSetoid_iff_sameCycle_or_flip [Finite C]
    (P : PlainMatching (C × Bool)) (x y : C × Bool) :
    (mateNodeSetoid P).r x.1 y.1 ↔ PortComponent P x y := by
  constructor
  · intro h
    have hmid := mateNodeSetoid_le_orbitNodeSetoid P h
    change PortComponent P (x.1,false) (y.1,false) at hmid
    have hstart : PortComponent P x (x.1,false) := portComponent_of_fst_eq P rfl
    have hend : PortComponent P (y.1,false) y := portComponent_of_fst_eq P rfl
    exact PortComponent.trans P hstart (PortComponent.trans P hmid hend)
  · intro h
    rcases h with h | h <;> obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    · have hn' : (step P)^[n] x=y := by simpa only [Equiv.Perm.coe_pow] using hn
      simpa only [hn'] using mateNodeSetoid_iterate P x n
    · have hn' : (step P)^[n] x=flipPort y := by simpa only [Equiv.Perm.coe_pow] using hn
      simpa only [hn',flipPort_fst] using mateNodeSetoid_iterate P x n

end EllipsoidFitting.Graph.InitialRootedWick.RootSkeleton.AlternatingCycle

end
