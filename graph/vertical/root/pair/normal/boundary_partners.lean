import graph.vertical.root.pair.normal.free_row_backward
import graph.vertical.root.pair.pretrace.ghost_budget
import graph.vertical.root.pair.outer.transfer_matching
import graph.vertical.initial.structural_inflation

/-!
# Boundary partners

This module collects the following parts, each in its own section:

- `backward_walk_transfer`: Genuine paired backward walks reach their outer endpoints together
- `mark_gram_endpoint`: A genuine normal marked H₂-to-Gram connection is at the original endpoint
- `boundary_partners`: Genuine normal source-boundary partners avoid outer and tangent circles
-/

/-! ## `backward_walk_transfer` -/

section

/-! # Genuine paired backward walks reach their outer endpoints together

Starting with an actual incoming pair at two literal chronological
positions, two-circle support forces both outgoing mates at the previous
edges. The actual normal free-row theorem then supplies the preceding
incoming pair. Induction reaches the original outer slots; unequal
termination would put a two-slot normal Gram circle in a one-slot outer
class, which is impossible. No terminal matching or path oracle is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite CompressedLiftGram OuterTransfer
variable {B : Type} [Fintype B]

omit [Fintype B] in
private theorem walkIncomingSlot_ext {τ : B→ FramedShape} {k : B→ Fin 3} {l : B→ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨f,a⟩
  rcases y with ⟨g,c⟩
  change f=g at hf
  subst g
  have h : a=c:=Fin.ext hv
  subst c
  rfl

omit [Fintype B] in
def walkIncomingAt (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (n : ℕ) (hn : n≤ l b) (u : Fin 2) : GlobalSlots (productDegree τ k l) :=
  if hz : n=0 then outerSlot τ k l b u else
    gramEdgeRightSlot τ k l b ⟨n-1,by omega⟩ u

 omit [Fintype B] in
 theorem walkIncomingAt_zero (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (hn : 0≤ l b) (u : Fin 2) : walkIncomingAt τ k l b 0 hn u=outerSlot τ k l b u := by
  simp [walkIncomingAt]

 omit [Fintype B] in
 theorem walkIncomingAt_succ (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (n : ℕ) (hn : n+1≤ l b) (u : Fin 2) :
    walkIncomingAt τ k l b (n+1) hn u=gramEdgeRightSlot τ k l b ⟨n,by omega⟩ u := by
  simp [walkIncomingAt]

 omit [Fintype B] in
 theorem walkIncomingAt_free (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (l b)) (hn : q.val≤ l b) (u : Fin 2) :
    walkIncomingAt τ k l b q.val hn u=freeIncomingSlot τ k l b q u := by
  by_cases hq : q.val=0
  · rw [show walkIncomingAt τ k l b q.val hn u=outerSlot τ k l b u by simp [walkIncomingAt,hq]]
    have he (w : Fin 2) : freeIncomingSlot τ k l b q w=outerSlot τ k l b w := by
      refine Fin.cases ?_ (fun t=>?_) w
      · apply walkIncomingSlot_ext
        · simp [freeIncomingSlot,freeRowSlot,freeRowFactor,hq,outerSlot]
        · rfl
      · have ht : t=0:=Subsingleton.elim _ _
        subst t
        apply walkIncomingSlot_ext
        · simp [freeIncomingSlot,freeRowSlot,freeRowFactor,hq,outerSlot]
          rfl
        · rfl
    exact (he u).symm
  · rw [freeIncomingSlot_eq_preceding τ k l b q (by omega)]
    simp only [walkIncomingAt,dite_eq_right hq,freePrecedingEdge]

section Actual
variable {d m : ℕ}
  (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (b g : B) (hbg : b≠g)
  (hR : ∀q : Fin (l b),(quotientPhysicalSupport (generatedRowSetoid τ k l W.val)
    (Quotient.mk _ (Sum.inr ⟨b,q.castSucc⟩))).card=2)
  (hCb : ∀(e : Fin (l b))(u : Fin 2),(quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val)
    (Quotient.mk _ (Sum.inr (Sum.inr ⟨b,e,u⟩)))).card=2)
  (hOuter : ∀u : Fin 2,(quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val)
    (Quotient.mk _ (Sum.inr (Sum.inl (b,u))))).card=2)
  (hij : i b≠j b) (hD : ∀e,(D b e).1≠(D b e).2)
include hbg hR hCb hOuter hij hD

 theorem normal_backward_walk_outer_pair (n m : ℕ) (hn : n≤ l b) (hm : m≤ l g)
    (π : Equiv.Perm (Fin 2))
    (hpair : ∀u,W.val.val (walkIncomingAt τ k l b n hn u)=walkIncomingAt τ k l g m hm (π u)) :
    n=m ∧∃ρ : Equiv.Perm (Fin 2),∀u,W.val.val (outerSlot τ k l b u)=outerSlot τ k l g (ρ u) := by
  induction n generalizing m π with
  | zero=>
    cases m with
    | zero=>
      refine ⟨rfl,π,?_⟩
      intro u
      simpa only [walkIncomingAt_zero] using hpair u
    | succ m=>
      have hp:=hpair 0
      rw [walkIncomingAt_zero,walkIncomingAt_succ] at hp
      have hc:=Quotient.sound (pretraceCircleSetoid_mate τ k l W.val (outerSlot τ k l b 0))
      rw [hp,gramEdgeRightSlot_circle,outerSlot_circle] at hc
      have hcg : (quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val)
          (Quotient.mk _ (Sum.inr (Sum.inr ⟨g,(⟨m,by omega⟩ : Fin (l g)),π 0⟩)))).card=2:=by
        rw [hc]
        exact hOuter 0
      exact False.elim (normalGramCircle_ne_outer_class τ k l W.val g ⟨m,by omega⟩ (π 0)
        hcg b 0 hc)
  | succ n ih=>
    cases m with
    | zero=>
      have hp:=hpair 0
      rw [walkIncomingAt_succ,walkIncomingAt_zero] at hp
      have hc:=Quotient.sound (pretraceCircleSetoid_mate τ k l W.val (gramEdgeRightSlot τ k l b ⟨n,by omega⟩ 0))
      rw [hp,gramEdgeRightSlot_circle,outerSlot_circle] at hc
      exact False.elim (normalGramCircle_ne_outer_class τ k l W.val b ⟨n,by omega⟩ 0
        (hCb _ _) g (π 0) hc.symm)
    | succ m=>
      let e : Fin (l b):=⟨n,by omega⟩
      let f : Fin (l g):=⟨m,by omega⟩
      have hright (u : Fin 2) : W.val.val (gramEdgeRightSlot τ k l b e u)=gramEdgeRightSlot τ k l g f (π u):=by
        simpa only [walkIncomingAt_succ] using hpair u
      have hleft (u : Fin 2) : W.val.val (freeOutgoingSlot τ k l b e u)=freeOutgoingSlot τ k l g f (π u):=
        normal_gram_right_pair_forces_left_pair τ k l W.val b g hbg e f u (π u) (hCb e u) (hright u)
      obtain ⟨ρ,hprev,_⟩:=normal_free_rows_backward_port_pair τ k l S C A D i j W b g hbg e f (hR e) π hleft hij hD
      have hprev' (u : Fin 2) : W.val.val (walkIncomingAt τ k l b n (by omega) u)=
          walkIncomingAt τ k l g m (by omega) (ρ u):=by
        rw [show walkIncomingAt τ k l b n (by omega) u=freeIncomingSlot τ k l b e u from
          walkIncomingAt_free τ k l b e (by omega) u,
          show walkIncomingAt τ k l g m (by omega) (ρ u)=freeIncomingSlot τ k l g f (ρ u) from
          walkIncomingAt_free τ k l g f (by omega) (ρ u)]
        exact hprev u
      obtain ⟨heq,σ,hσ⟩:=ih m (by omega) (by omega) ρ hprev'
      exact ⟨by omega,σ,hσ⟩
end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `mark_gram_endpoint` -/

section

/-! # A genuine normal marked H₂-to-Gram connection is at the original endpoint

Two actual marked Gaussian slots exhaust their partner Gram circle. Both
literal Gram endpoint rows therefore belong to the marked root's generated
sample class. If that class has only two physical rows, the Gram edge is
forced to be the last edge of the same original copy.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type} [Fintype B]
namespace NormalMarkedGram

omit [Fintype B] in
private theorem two_support_cover {T : Type*} [Fintype T] (r : Setoid T) (a b : T)
    (hab : a≠b) (hb : r.r b a)
    (hc : (quotientPhysicalSupport r (Quotient.mk r a)).card=2) :
    ∀x,r.r x a→ x=a ∨ x=b := by
  have hs : ({a,b} : Finset T)⊆quotientPhysicalSupport r (Quotient.mk r a) := by
    intro x hx
    have hx' : x=a ∨ x=b := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hx
    rcases hx' with rfl|rfl
    · simp only [quotientPhysicalSupport,Finset.mem_filter,Finset.mem_univ,true_and]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound hb⟩
  have he : ({a,b} : Finset T)=quotientPhysicalSupport r (Quotient.mk r a) :=
    Finset.eq_of_subset_of_card_le hs (by simpa only [Finset.card_pair hab] using hc.le)
  intro x hx
  have hm : x∈quotientPhysicalSupport r (Quotient.mk r a):=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound hx⟩
  rw [←he] at hm
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hm

 def markFactor (τ : B→ FramedShape) (l : B→ℕ) (b : B) (c : Fin 2) : ProductFactor τ l :=
  ⟨b,Sum.inl (Sum.inr ⟨c.val+2,by have h:=c.isLt;omega⟩)⟩

 def markCircle (τ : B→ FramedShape) (l : B→ℕ) (b : B) (c : Fin 2) : PhysicalCircle τ l :=
  Sum.inl ⟨b,⟨c.val,by have h:=c.isLt;omega⟩⟩

 def markSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (c : Fin 2)
    (hdegree : productDegree τ k l (markFactor τ l b c)=2) (r : Fin 2) :
    GlobalSlots (productDegree τ k l) :=
  ⟨markFactor τ l b c,⟨r.val,by rw [hdegree];exact r.isLt⟩⟩

 omit [Fintype B] in
 theorem markSlot_circle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (c : Fin 2)
    (hd : productDegree τ k l (markFactor τ l b c)=2) (r : Fin 2) :
    factorCircle τ l (markSlot τ k l b c hd r).1=markCircle τ l b c := by
  fin_cases c <;> rfl

 omit [Fintype B] in
 theorem markSlot_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (c : Fin 2)
    (hd : productDegree τ k l (markFactor τ l b c)=2) (r : Fin 2) :
    factorRow τ l (markSlot τ k l b c hd r).1=Sum.inr ⟨b,Fin.last (l b)⟩ := by
  fin_cases c <;> rfl

 omit [Fintype B] in
 theorem markSlot_zero_ne_one (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (c : Fin 2)
    (hd : productDegree τ k l (markFactor τ l b c)=2) :
    markSlot τ k l b c hd 0≠markSlot τ k l b c hd 1 := by
  intro h
  have hh:=congrArg (fun z : GlobalSlots (productDegree τ k l)=>z.2.val) h
  change (0 : ℕ)=1 at hh
  omega

section Actual
variable {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (b : B) (c : Fin 2) (hd : productDegree τ k l (markFactor τ l b c)=2)
  (g : B) (e : Fin (l g)) (u : Fin 2)
  (hfirst : factorCircle τ l (W.val.val (markSlot τ k l b c hd 0)).1=
    Sum.inr (Sum.inr ⟨g,e,u⟩))
  (hcircle : (quotientPhysicalSupport (OuterTransfer.pretraceCircleSetoid τ k l W.val)
    (Quotient.mk _ (markCircle τ l b c))).card=2)

include hfirst hcircle
 theorem both_gram_endpoint_rows_related :
    (generatedRowSetoid τ k l W.val).r (Sum.inr ⟨g,e.castSucc⟩) (Sum.inr ⟨b,Fin.last (l b)⟩) ∧
    (generatedRowSetoid τ k l W.val).r (Sum.inr ⟨g,e.succ⟩) (Sum.inr ⟨b,Fin.last (l b)⟩) := by
  have hzero:=OuterTransfer.pretraceCircleSetoid_mate τ k l W.val (markSlot τ k l b c hd 0)
  rw [markSlot_circle,hfirst] at hzero
  have hne : markCircle τ l b c≠Sum.inr (Sum.inr ⟨g,e,u⟩):=by intro h;cases h
  have hcover:=two_support_cover (OuterTransfer.pretraceCircleSetoid τ k l W.val)
    (markCircle τ l b c) (Sum.inr (Sum.inr ⟨g,e,u⟩)) hne hzero hcircle
  have hone:=OuterTransfer.pretraceCircleSetoid_mate τ k l W.val (markSlot τ k l b c hd 1)
  rw [markSlot_circle] at hone
  have hsecond : factorCircle τ l (W.val.val (markSlot τ k l b c hd 1)).1=
      Sum.inr (Sum.inr ⟨g,e,u⟩) := by
    rcases hcover _ hone with h|h
    · exact False.elim (protected_source_slot_mate_circle_ne τ k l S C A D i j W
        (markSlot τ k l b c hd 1) b ⟨c.val,by have h:=c.isLt;omega⟩
          (markSlot_circle τ k l b c hd 1) h)
    · exact h
  have hrow0:=generatedRowSetoid_mate τ k l W.val (markSlot τ k l b c hd 0)
  have hrow1:=generatedRowSetoid_mate τ k l W.val (markSlot τ k l b c hd 1)
  rw [markSlot_row] at hrow0 hrow1
  have hneq : W.val.val (markSlot τ k l b c hd 0)≠W.val.val (markSlot τ k l b c hd 1):=
    fun h=>markSlot_zero_ne_one τ k l b c hd (W.val.val.injective h)
  rcases gramPhysicalCircle_slots τ k l g e u _ hfirst with h0|h0
  · rw [h0,freeOutgoingSlot_row] at hrow0
    rcases gramPhysicalCircle_slots τ k l g e u _ hsecond with h1|h1
    · exact False.elim (hneq (h0.trans h1.symm))
    · rw [h1,gramEdgeRightSlot_row] at hrow1
      exact ⟨hrow0,hrow1⟩
  · rw [h0,gramEdgeRightSlot_row] at hrow0
    rcases gramPhysicalCircle_slots τ k l g e u _ hsecond with h1|h1
    · rw [h1,freeOutgoingSlot_row] at hrow1
      exact ⟨hrow1,hrow0⟩
    · exact False.elim (hneq (h0.trans h1.symm))

 theorem partner_is_last_original_edge
    (hrow : (quotientPhysicalSupport (generatedRowSetoid τ k l W.val)
      (Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩))).card=2) :
    g=b ∧ e.val+1=l g := by
  obtain ⟨hleft,hright⟩:=both_gram_endpoint_rows_related τ k l S C A D i j W b c hd g e u hfirst hcircle
  have hleftne : (Sum.inr (⟨b,Fin.last (l b)⟩ : WalkRows l) : PhysicalRow τ l)≠Sum.inr ⟨g,e.castSucc⟩ := by
    intro h
    have hh:=Sigma.mk.inj_iff.mp (Sum.inr.inj h)
    have hbg:b=g:=hh.1
    subst g
    have hv:=congrArg Fin.val (eq_of_heq hh.2)
    change l b=e.val at hv
    have he:=e.isLt
    omega
  have hcover:=two_support_cover (generatedRowSetoid τ k l W.val)
    (Sum.inr ⟨b,Fin.last (l b)⟩) (Sum.inr ⟨g,e.castSucc⟩) hleftne hleft hrow
  rcases hcover _ hright with he|he
  · have hh:=Sigma.mk.inj_iff.mp (Sum.inr.inj he)
    have hgb:g=b:=hh.1
    refine ⟨hgb,?_⟩
    subst b
    have hv:=congrArg Fin.val (eq_of_heq hh.2)
    exact hv
  · have hh:=Sigma.mk.inj_iff.mp (Sum.inr.inj he)
    have hv:=congrArg Fin.val (eq_of_heq hh.2)
    change e.val+1=e.val at hv
    omega
end Actual
end NormalMarkedGram
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `boundary_partners` -/

section

/-! # Genuine normal source-boundary partners avoid outer and tangent circles

The literal root H₁ and its original old-source H₁ have different source
samples. A normal two-physical-circle class forces both mates into its
actual second circle. Hence that circle cannot be an outer one-slot port,
or a Gram edge whose two endpoints already lie in the marked root class.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport
variable {B : Type} [Fintype B]
namespace NormalMarkedGram

private theorem normal_circle_cover {τ : B→ FramedShape} {l : B→ℕ}
    (r : Setoid (PhysicalCircle τ l))
    (a b : PhysicalCircle τ l) (hab : a≠b) (hb : r.r b a)
    (hc : (quotientPhysicalSupport r (Quotient.mk r a)).card=2) :
    ∀x,r.r x a→ x=a ∨ x=b := by
  have hs : ({a,b} : Finset (PhysicalCircle τ l))⊆quotientPhysicalSupport r (Quotient.mk r a) := by
    intro x hx
    have hx' : x=a ∨ x=b:=by simpa only [Finset.mem_insert,Finset.mem_singleton] using hx
    rcases hx' with rfl|rfl
    · simp only [quotientPhysicalSupport,Finset.mem_filter,Finset.mem_univ,true_and]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound hb⟩
  have he : ({a,b} : Finset (PhysicalCircle τ l))=quotientPhysicalSupport r (Quotient.mk r a):=
    Finset.eq_of_subset_of_card_le hs (by simpa only [Finset.card_pair hab] using hc.le)
  intro x hx
  have hm : x∈quotientPhysicalSupport r (Quotient.mk r a):=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound hx⟩
  rw [←he] at hm
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hm

 def boundaryColumn (σ : FramedShape) (u : Fin 2) : Fin (σ.interior+2):=
  ⟨u.val,by have h:=u.isLt;omega⟩

 def boundaryCircle (τ : B→ FramedShape) (l : B→ℕ) (b : B) (u : Fin 2) : PhysicalCircle τ l :=
  Sum.inl ⟨b,(boundaryColumn (τ b) u).succ.succ⟩

noncomputable def boundaryOldRow (σ : FramedShape) (hσ : ProperHorizontalShape σ) (u : Fin 2) : Fin σ.squares :=
  Classical.choose (InitialRootedWick.source_circle_has_positive_incidence hσ (boundaryColumn σ u))

 theorem boundaryOldRow_positive (σ : FramedShape) (hσ : ProperHorizontalShape σ) (u : Fin 2) :
    0<σ.edge (boundaryOldRow σ hσ u) (boundaryColumn σ u) :=
  Classical.choose_spec (InitialRootedWick.source_circle_has_positive_incidence hσ (boundaryColumn σ u))

omit [Fintype B] in
noncomputable def boundaryOldSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (hτ : ProperHorizontalShape (τ b)) (u : Fin 2) : GlobalSlots (productDegree τ k l):=
  sourceSlot τ k l b (boundaryOldRow (τ b) hτ u)
    ⟨boundaryColumn (τ b) u,⟨0,boundaryOldRow_positive (τ b) hτ u⟩⟩

 def boundaryRootSlot (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (u : Fin 2) :
    GlobalSlots (productDegree τ k l):=
  ⟨⟨b,Sum.inl (Sum.inr ⟨u.val+4,by have h:=u.isLt;omega⟩)⟩,
    ⟨0,by fin_cases u <;> change 0<1 <;> omega⟩⟩

 omit [Fintype B] in
 theorem boundaryOldSlot_circle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (hτ : ProperHorizontalShape (τ b)) (u : Fin 2) :
    factorCircle τ l (boundaryOldSlot τ k l b hτ u).1=boundaryCircle τ l b u := rfl

 omit [Fintype B] in
 theorem boundaryRootSlot_circle (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (u : Fin 2) :
    factorCircle τ l (boundaryRootSlot τ k l b u).1=boundaryCircle τ l b u := by
  fin_cases u <;> rfl

 omit [Fintype B] in
 theorem boundaryOldSlot_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (hτ : ProperHorizontalShape (τ b)) (u : Fin 2) :
    factorRow τ l (boundaryOldSlot τ k l b hτ u).1=Sum.inl ⟨b,boundaryOldRow (τ b) hτ u⟩ := rfl

 omit [Fintype B] in
 theorem boundaryRootSlot_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) (u : Fin 2) :
    factorRow τ l (boundaryRootSlot τ k l b u).1=Sum.inr ⟨b,Fin.last (l b)⟩ := by
  fin_cases u <;> rfl

 theorem boundaryOldRows_distinct (σ : FramedShape) (hσ : ProperHorizontalShape σ) :
    boundaryOldRow σ hσ 0≠boundaryOldRow σ hσ 1 := by
  intro h
  have h0:=boundaryOldRow_positive σ hσ 0
  have h1:=boundaryOldRow_positive σ hσ 1
  rw [←h] at h1
  rcases ChildTransport.row_endpoint_nonincidence hσ (boundaryOldRow σ hσ 0) with hL|hR
  · change 0<σ.edge (boundaryOldRow σ hσ 0) 0 at h0
    omega
  · change 0<σ.edge (boundaryOldRow σ hσ 0) 1 at h1
    omega

section Actual
variable {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
  (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
  (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
  (W : GlobalNumericPairing (productDegree τ k l)
    (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
  (b : B) (hτ : ProperHorizontalShape (τ b)) (v : Fin 2)
  (hcircle : (quotientPhysicalSupport (OuterTransfer.pretraceCircleSetoid τ k l W.val)
    (Quotient.mk _ (boundaryCircle τ l b v))).card=2)

include hτ hcircle
 theorem boundary_actual_partner_constant :
    factorCircle τ l (W.val.val (boundaryOldSlot τ k l b hτ v)).1=
      factorCircle τ l (W.val.val (boundaryRootSlot τ k l b v)).1 := by
  have h0:=OuterTransfer.pretraceCircleSetoid_mate τ k l W.val (boundaryRootSlot τ k l b v)
  rw [boundaryRootSlot_circle] at h0
  have hne : boundaryCircle τ l b v≠factorCircle τ l (W.val.val (boundaryRootSlot τ k l b v)).1 := by
    intro h
    exact protected_source_slot_mate_circle_ne τ k l S C A D i j W (boundaryRootSlot τ k l b v)
      b (boundaryColumn (τ b) v).succ.succ (boundaryRootSlot_circle τ k l b v) h.symm
  have hcover:=normal_circle_cover (OuterTransfer.pretraceCircleSetoid τ k l W.val)
    (boundaryCircle τ l b v) _ hne h0 hcircle
  have h1:=OuterTransfer.pretraceCircleSetoid_mate τ k l W.val (boundaryOldSlot τ k l b hτ v)
  rw [boundaryOldSlot_circle] at h1
  rcases hcover _ h1 with h|h
  · exact False.elim (protected_source_slot_mate_circle_ne τ k l S C A D i j W
      (boundaryOldSlot τ k l b hτ v) b (boundaryColumn (τ b) v).succ.succ
        (boundaryOldSlot_circle τ k l b hτ v) h)
  · exact h

 theorem boundary_partner_not_outer (g : B) (u : Fin 2) :
    factorCircle τ l (W.val.val (boundaryRootSlot τ k l b v)).1≠Sum.inr (Sum.inl (g,u)) := by
  intro h
  have h1:=(boundary_actual_partner_constant τ k l S C A D i j W b hτ v hcircle).trans h
  have he:=(outerPhysicalCircle_slot_unique τ k l g u _ h1).trans
    (outerPhysicalCircle_slot_unique τ k l g u _ h).symm
  have hh:=congrArg (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1) (W.val.val.injective he)
  rw [boundaryOldSlot_row,boundaryRootSlot_row] at hh
  cases hh

 theorem boundary_partner_not_tangent_gram
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (g : B) (e : Fin (l g)) (u : Fin 2)
    (hleft : (generatedRowSetoid τ k l W.val).r (Sum.inr ⟨g,e.castSucc⟩) (Sum.inr ⟨b,Fin.last (l b)⟩))
    (hright : (generatedRowSetoid τ k l W.val).r (Sum.inr ⟨g,e.succ⟩) (Sum.inr ⟨b,Fin.last (l b)⟩)) :
    factorCircle τ l (W.val.val (boundaryRootSlot τ k l b v)).1≠Sum.inr (Sum.inr ⟨g,e,u⟩) := by
  intro h
  have h1:=(boundary_actual_partner_constant τ k l S C A D i j W b hτ v hcircle).trans h
  have hm:=generatedRowSetoid_mate τ k l W.val (boundaryOldSlot τ k l b hτ v)
  rw [boundaryOldSlot_row] at hm
  have hr : (generatedRowSetoid τ k l W.val).r
      (Sum.inl ⟨b,boundaryOldRow (τ b) hτ v⟩) (Sum.inr ⟨b,Fin.last (l b)⟩) := by
    rcases gramPhysicalCircle_slots τ k l g e u _ h1 with he|he
    · rw [he,freeOutgoingSlot_row] at hm
      exact (generatedRowSetoid τ k l W.val).trans ((generatedRowSetoid τ k l W.val).symm hm) hleft
    · rw [he,gramEdgeRightSlot_row] at hm
      exact (generatedRowSetoid τ k l W.val).trans ((generatedRowSetoid τ k l W.val).symm hm) hright
  have hc:=generatedRowSetoid_le_numeric τ k l S C A D i j W hanchor hr
  change (S b) (boundaryOldRow (τ b) hτ v).succ=A b (Fin.last (l b)) at hc
  rw [hanchor] at hc
  have hbad:=congrArg Fin.val ((S b).injective hc)
  change (boundaryOldRow (τ b) hτ v).val+1=0 at hbad
  omega
end Actual
end NormalMarkedGram
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
