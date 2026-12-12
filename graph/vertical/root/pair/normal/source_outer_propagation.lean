import graph.vertical.root.pair.generated.normal_source_old_receivers
import graph.vertical.root.pair.normal.free_row_backward
import graph.vertical.root.pair.normal.boundary_partners
import graph.vertical.root.pair.pretrace.outer_pair_fibers

/-!
# Source outer propagation

This module collects the following parts, each in its own section:

- `root_boundary_port_pair`: The two actual root boundary ports pair with the partner boundary ports
- `root_incoming_port_pair`: The true incoming root pair is forced after the boundary pair
- `source_outer_propagation`: Actual normal source-root transport reaches the computed outer matching
-/

/-! ## `root_boundary_port_pair` -/

section

/-! # The two actual root boundary ports pair with the partner boundary ports

The old endpoint of each normal boundary circle has a genuine old-source
receiver. Its root endpoint shares that SAME receiver physical circle.
An original slot at the derived partner root on such an old-source circle
must be a literal boundary H₁ slot. Thus the two boundary ports exhaust a
true Fin2 permutation before the remaining incoming pair is propagated.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

omit [Fintype B] in
private theorem boundaryPairSlot_ext {τ : B→ FramedShape} {k : B→ Fin 3} {l : B→ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨f,a⟩
  rcases y with ⟨g,c⟩
  change f=g at hf
  subst g
  have h : a=c:=Fin.ext hv
  subst c
  rfl

 omit [Fintype B] in
 theorem old_row_factor_circle_old (τ : B→ FramedShape) (l : B→ℕ)
    (f : ProductFactor τ l) (a : B) (q : Fin (τ a).squares)
    (hr : factorRow τ l f=Sum.inl ⟨a,q⟩) :
    ∃c : Fin ((τ a).interior+2),factorCircle τ l f=sourcePhysicalCircle τ l ⟨a,c⟩ := by
  have hb:=congrArg (physicalRowCopy τ l) hr
  rw [physicalRowCopy_factorRow] at hb
  rcases f with ⟨g,f⟩
  change g=a at hb
  subst g
  cases f with
  | inr x=>cases hr
  | inl f=>
    cases f with
    | inr v=>cases hr
    | inl x=>exact ⟨x.2,rfl⟩

 omit [Fintype B] in
 theorem root_slot_on_old_source_circle_is_boundary
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (g a : B) (c : Fin ((τ a).interior+2)) (z : GlobalSlots (productDegree τ k l))
    (hr : factorRow τ l z.1=Sum.inr ⟨g,Fin.last (l g)⟩)
    (hc : factorCircle τ l z.1=sourcePhysicalCircle τ l ⟨a,c⟩) :
    ∃v : Fin 2,z=NormalMarkedGram.boundaryRootSlot τ k l g v := by
  have hb:=congrArg (physicalRowCopy τ l) hr
  rw [physicalRowCopy_factorRow] at hb
  rcases z with ⟨⟨h,f⟩,u⟩
  change h=g at hb
  subst h
  cases f with
  | inr x=>cases hc
  | inl f=>
    cases f with
    | inl x=>cases hr
    | inr v=>
      have hb:=congrArg (physicalCircleCopy τ l) hc
      rw [physicalCircleCopy_factorCircle] at hb
      change g=a at hb
      subst a
      fin_cases v
      · cases hc
      · cases hc
      · have hv:=congrArg (fun x : PhysicalCircle τ l=>match x with | Sum.inl x=>x.2.val | _=>0) hc
        change 0=c.val+2 at hv
        omega
      · have hv:=congrArg (fun x : PhysicalCircle τ l=>match x with | Sum.inl x=>x.2.val | _=>0) hc
        change 1=c.val+2 at hv
        omega
      · refine ⟨0,?_⟩
        apply boundaryPairSlot_ext
        · rfl
        · have hu:=u.isLt
          change u.val<1 at hu
          change u.val=0
          omega
      · refine ⟨1,?_⟩
        apply boundaryPairSlot_ext
        · rfl
        · have hu:=u.isLt
          change u.val<1 at hu
          change u.val=0
          omega

 omit [Fintype B] in
 theorem boundaryRootSlot_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B) :
    Function.Injective (NormalMarkedGram.boundaryRootSlot τ k l b) := by
  intro u v h
  have hc:=congrArg (fun z : GlobalSlots (productDegree τ k l)=>factorCircle τ l z.1) h
  rw [NormalMarkedGram.boundaryRootSlot_circle,NormalMarkedGram.boundaryRootSlot_circle] at hc
  have hv:=congrArg (fun x : SourceCircles τ=>x.2.val) (Sum.inl.inj hc)
  change u.val+2=v.val+2 at hv
  exact Fin.ext (by omega)

 theorem generated_normal_root_boundary_port_pair
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (b : B) (hk : k b≠0) (hij : i b≠j b) (hD : ∀e,(D b e).1≠(D b e).2)
    (hR : ∀q : Fin (τ b).squares,
      (quotientPhysicalSupport (generatedRowSetoid τ k l W.val) (Quotient.mk _ (Sum.inl ⟨b,q⟩))).card=2)
    (hC : ∀c : Fin ((τ b).interior+2),
      (quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val) (Quotient.mk _ (sourcePhysicalCircle τ l ⟨b,c⟩))).card=2)
    (hroot : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=
      ghostRootClass τ l k W.val b}=2)
    (huncut : ¬HasCircleRowCut τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k b))) :
    ∃g : B,g≠b ∧
      Quotient.mk (generatedRowSetoid τ k l W.val) (Sum.inr ⟨g,Fin.last (l g)⟩)=ghostRootClass τ l k W.val b ∧
      (∀z : GlobalSlots (productDegree τ k l),factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩→
        factorRow τ l (W.val.val z).1=Sum.inr ⟨g,Fin.last (l g)⟩) ∧
      ∃π : Equiv.Perm (Fin 2),∀v,
        W.val.val (NormalMarkedGram.boundaryRootSlot τ k l b v)=NormalMarkedGram.boundaryRootSlot τ k l g (π v) := by
  obtain ⟨g,⟨hgb,hgR,hgm⟩,_⟩:=generated_normal_ghost_root_partner
    τ k l S C A D i j W hshape hanchor b hk hij hD hR hC hroot huncut
  have hold:=generated_normal_source_receiver_rows_old τ k l S C A D i j W
    hshape hanchor b hk hij hD hR hC hroot huncut
  have hm (v : Fin 2) : ∃w : Fin 2,
      W.val.val (NormalMarkedGram.boundaryRootSlot τ k l b v)=NormalMarkedGram.boundaryRootSlot τ k l g w:=by
    obtain ⟨a,q,hq⟩:=hold (NormalMarkedGram.boundaryOldRow (τ b) (hshape b) v)
      ⟨NormalMarkedGram.boundaryColumn (τ b) v,⟨0,NormalMarkedGram.boundaryOldRow_positive (τ b) (hshape b) v⟩⟩
    obtain ⟨c,hc⟩:=old_row_factor_circle_old τ l
      (W.val.val (NormalMarkedGram.boundaryOldSlot τ k l b (hshape b) v)).1 a q hq
    have hconst:=NormalMarkedGram.boundary_actual_partner_constant τ k l S C A D i j W b (hshape b) v
      (hC (NormalMarkedGram.boundaryColumn (τ b) v))
    exact root_slot_on_old_source_circle_is_boundary τ k l g a c _
      (hgm _ (NormalMarkedGram.boundaryRootSlot_row τ k l b v)) (hconst.symm.trans hc)
  let F : Fin 2→ Fin 2:=fun v=>Classical.choose (hm v)
  have hF (v : Fin 2) : W.val.val (NormalMarkedGram.boundaryRootSlot τ k l b v)=
      NormalMarkedGram.boundaryRootSlot τ k l g (F v):=Classical.choose_spec (hm v)
  have hi : Function.Injective F:=by
    intro u v h
    apply boundaryRootSlot_injective τ k l b
    apply W.val.val.injective
    exact (hF u).trans ((congrArg (NormalMarkedGram.boundaryRootSlot τ k l g) h).trans (hF v).symm)
  let π : Equiv.Perm (Fin 2):=Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  exact ⟨g,hgb,hgR,hgm,π,hF⟩
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `root_incoming_port_pair` -/

section

/-! # The true incoming root pair is forced after the boundary pair

Each incoming circle meets a genuine row cut: this is literal at an
outer port; at a final Gram edge, an uncut class would put its preceding
row into the derived two-root row fiber. A normal two-circle class with a
row cut contains no H₂ factor. The already paired root boundary ports
then leave exactly the partner's incoming pair for the original mates.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

omit [Fintype B] in
private theorem incomingPairSlot_ext {τ : B→ FramedShape} {k : B→ Fin 3} {l : B→ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨f,a⟩
  rcases y with ⟨g,c⟩
  change f=g at hf
  subst g
  have h : a=c:=Fin.ext hv
  subst c
  rfl

 omit [Fintype B] in
 theorem lastIncomingSlot_eq_outer (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (hl : l b=0) (u : Fin 2) : lastIncomingSlot τ k l b u=outerSlot τ k l b u := by
  fin_cases u <;> apply incomingPairSlot_ext
  all_goals first | simp [lastIncomingSlot,lastIncomingFactor,hl,outerSlot] <;> rfl | rfl

 omit [Fintype B] in
 theorem lastIncomingSlot_eq_last_gram (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (hl : l b≠0) (u : Fin 2) :
    lastIncomingSlot τ k l b u=gramEdgeRightSlot τ k l b ⟨l b-1,by omega⟩ u := by
  apply incomingPairSlot_ext
  · simp only [lastIncomingSlot,lastIncomingFactor,dite_eq_right hl,gramEdgeRightSlot]
  · rfl

 theorem normal_cut_circle_no_degree_two_slot (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (K : Quotient (pretraceCircleSetoid τ k l P))
    (hn : (quotientPhysicalSupport (pretraceCircleSetoid τ k l P) K).card=2)
    (hcut : HasCircleRowCut τ l k P K) (z : GlobalSlots (productDegree τ k l))
    (hz : Quotient.mk (pretraceCircleSetoid τ k l P) (factorCircle τ l z.1)=K) :
    productDegree τ k l z.1≠2 := by
  intro h2
  obtain ⟨R,c,hc⟩:=hcut
  have hb:=h2PhysicalCirclesInClass_card_le_continuation_of_rowCut τ l k hshape P R K ⟨c,hc⟩
  have hm : factorCircle τ l z.1∈h2PhysicalCirclesInClass τ l k P K:=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,⟨z.1,h2,rfl⟩⟩
  have hp:=Finset.card_pos.mpr ⟨factorCircle τ l z.1,hm⟩
  rw [hn] at hb
  omega

 theorem paired_normal_roots_incoming_has_rowCut
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (b g : B) (hgb : g≠b)
    (hg : Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨g,Fin.last (l g)⟩)=ghostRootClass τ l k P b)
    (hn : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=ghostRootClass τ l k P b}=2)
    (u : Fin 2) : HasCircleRowCut τ l k P
      (Quotient.mk (pretraceCircleSetoid τ k l P) (factorCircle τ l (lastIncomingSlot τ k l b u).1)) := by
  by_cases hl : l b=0
  · rw [lastIncomingSlot_eq_outer τ k l b hl,outerSlot_circle]
    exact outerCircle_hasCircleRowCut τ l k P b u
  · rw [lastIncomingSlot_eq_last_gram τ k l b hl,gramEdgeRightSlot_circle]
    by_contra huncut
    let e : Fin (l b):=⟨l b-1,by omega⟩
    have he : e.succ=Fin.last (l b):=Fin.ext (by dsimp [e];omega)
    have hr:=uncutGramCircle_endpoint_row_eq τ l k hshape P b e u huncut
    rw [he] at hr
    let F:={r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=ghostRootClass τ l k P b}
    let a₀ : F:=⟨Sum.inr ⟨b,Fin.last (l b)⟩,rfl⟩
    let a₁ : F:=⟨Sum.inr ⟨g,Fin.last (l g)⟩,hg⟩
    let a₂ : F:=⟨Sum.inr ⟨b,e.castSucc⟩,hr⟩
    have h10 : a₁≠a₀:=by
      intro h
      exact hgb (congrArg (fun x : F=>physicalRowCopy τ l x.val) h)
    have h20 : a₂≠a₀:=by
      intro h
      have hv:=congrArg (fun x : F=>match x.val with | Sum.inl _=>0 | Sum.inr x=>x.2.val) h
      change e.val=l b at hv
      exact (Nat.ne_of_lt e.isLt) hv
    obtain ⟨v,hv,hu⟩:=(Nat.card_eq_two_iff' a₀).mp hn
    have h21 : a₂=a₁:=(hu a₂ h20).trans (hu a₁ h10).symm
    exact hgb (congrArg (fun x : F=>physicalRowCopy τ l x.val) h21).symm

 theorem generated_normal_root_incoming_port_pair
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (b : B) (hk : k b≠0) (hij : i b≠j b) (hD : ∀e,(D b e).1≠(D b e).2)
    (hR : ∀q : Fin (τ b).squares,
      (quotientPhysicalSupport (generatedRowSetoid τ k l W.val) (Quotient.mk _ (Sum.inl ⟨b,q⟩))).card=2)
    (hC : ∀c : Fin ((τ b).interior+2),
      (quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val) (Quotient.mk _ (sourcePhysicalCircle τ l ⟨b,c⟩))).card=2)
    (hroot : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=
      ghostRootClass τ l k W.val b}=2)
    (huncut : ¬HasCircleRowCut τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k b)))
    (hin : ∀u : Fin 2,(quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val)
      (Quotient.mk _ (factorCircle τ l (lastIncomingSlot τ k l b u).1))).card=2) :
    ∃g : B,g≠b ∧
      Quotient.mk (generatedRowSetoid τ k l W.val) (Sum.inr ⟨g,Fin.last (l g)⟩)=ghostRootClass τ l k W.val b ∧
      ∃ρ : Equiv.Perm (Fin 2),∀u,W.val.val (lastIncomingSlot τ k l b u)=lastIncomingSlot τ k l g (ρ u) := by
  obtain ⟨g,hgb,hgR,hgm,π,hπ⟩:=generated_normal_root_boundary_port_pair
    τ k l S C A D i j W hshape hanchor b hk hij hD hR hC hroot huncut
  have hnotH2 (u : Fin 2) : productDegree τ k l (W.val.val (lastIncomingSlot τ k l b u)).1≠2:=by
    exact normal_cut_circle_no_degree_two_slot τ l k hshape W.val _ (hin u)
      (paired_normal_roots_incoming_has_rowCut τ l k hshape W.val b g hgb hgR hroot u) _
      (Quotient.sound (pretraceCircleSetoid_mate τ k l W.val (lastIncomingSlot τ k l b u)))
  have hm (u : Fin 2) : ∃v,W.val.val (lastIncomingSlot τ k l b u)=lastIncomingSlot τ k l g v:=by
    let z:=W.val.val (lastIncomingSlot τ k l b u)
    have hz : factorRow τ l z.1=Sum.inr ⟨g,Fin.last (l g)⟩:=hgm _ (lastIncomingSlot_row τ k l b u)
    by_cases hmove : MovingFactor τ l z.1
    · obtain ⟨v,hv⟩:=lastIncomingSlot_covers τ k l g z hmove hz
      exact ⟨v,hv.symm⟩
    · obtain ⟨x,hx⟩:=anchoredRootFixedSlot_covers τ k l g z hmove hz
      have hhi:=originalFactorDegree_le_two τ k l hshape z.1
      have hlo : 0< productDegree τ k l z.1:=lt_of_le_of_lt (Nat.zero_le _) z.2.isLt
      have h1 : productDegree τ k l (anchoredRootFixedSlot τ k l g x).1=1:=by
        rw [hx]
        have hne:=hnotH2 u
        change productDegree τ k l z.1≠2 at hne
        omega
      obtain ⟨v,hv⟩:=anchoredRootFixed_degree_one_boundary τ k l g x h1
      have hzv : z=NormalMarkedGram.boundaryRootSlot τ k l g v:=hx.symm.trans hv
      have hp:=hπ (π.symm v)
      rw [π.apply_symm_apply] at hp
      have hbad:=W.val.val.injective (hzv.trans hp.symm)
      have hmoving:=lastIncomingFactor_moving τ l b u
      change MovingFactor τ l (lastIncomingSlot τ k l b u).1 at hmoving
      rw [hbad] at hmoving
      change (π.symm v).val+4<2 at hmoving
      omega
  let F : Fin 2→ Fin 2:=fun u=>Classical.choose (hm u)
  have hF (u : Fin 2) : W.val.val (lastIncomingSlot τ k l b u)=lastIncomingSlot τ k l g (F u):=
    Classical.choose_spec (hm u)
  have hi : Function.Injective F:=by
    intro u v h
    apply lastIncomingSlot_injective τ k l b
    apply W.val.val.injective
    exact (hF u).trans ((congrArg (lastIncomingSlot τ k l g) h).trans (hF v).symm)
  let ρ : Equiv.Perm (Fin 2):=Equiv.ofBijective F ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  exact ⟨g,hgb,hgR,ρ,hF⟩
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `source_outer_propagation` -/

section

/-! # Actual normal source-root transport reaches the computed outer matching

The source boundary and the remaining root incoming ports are derived
from the original Wick matching. Literal backward chronology then reaches
the outer ports simultaneously. The exact pretrace pair-fiber theorem
identifies those original mates with the computed outer matching itself;
no normal partner or terminal matching is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem walkIncomingAt_last (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (u : Fin 2) : walkIncomingAt τ k l b (l b) (Nat.le_refl _) u=lastIncomingSlot τ k l b u := by
  by_cases hl : l b=0
  · rw [lastIncomingSlot_eq_outer τ k l b hl]
    simp only [walkIncomingAt,dite_eq_left hl]
  · rw [lastIncomingSlot_eq_last_gram τ k l b hl]
    simp only [walkIncomingAt,dite_eq_right hl]

 theorem generated_normal_source_outer_propagation
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (b : B) (hk : k b≠0) (hij : i b≠j b) (hD : ∀e,(D b e).1≠(D b e).2)
    (hR : ∀q : Fin (τ b).squares,
      (quotientPhysicalSupport (generatedRowSetoid τ k l W.val) (Quotient.mk _ (Sum.inl ⟨b,q⟩))).card=2)
    (hC : ∀c : Fin ((τ b).interior+2),
      (quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val) (Quotient.mk _ (sourcePhysicalCircle τ l ⟨b,c⟩))).card=2)
    (hroot : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=
      ghostRootClass τ l k W.val b}=2)
    (huncut : ¬HasCircleRowCut τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k b)))
    (hFreeR : ∀q : Fin (l b),(quotientPhysicalSupport (generatedRowSetoid τ k l W.val)
      (Quotient.mk _ (Sum.inr ⟨b,q.castSucc⟩))).card=2)
    (hGramC : ∀(e : Fin (l b))(u : Fin 2),(quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val)
      (Quotient.mk _ (Sum.inr (Sum.inr ⟨b,e,u⟩)))).card=2)
    (hOuter : ∀u : Fin 2,(quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val)
      (Quotient.mk _ (Sum.inr (Sum.inl (b,u))))).card=2) :
    ∃g : B,g≠b ∧l b=l g ∧∃ρ : Equiv.Perm (Fin 2),
      (∀u,W.val.val (outerSlot τ k l b u)=outerSlot τ k l g (ρ u)) ∧
      ∀u,(actualOuterMatching τ k l hshape W.val).val (b,u)=(g,ρ u) := by
  have hin (u : Fin 2) : (quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val)
      (Quotient.mk _ (factorCircle τ l (lastIncomingSlot τ k l b u).1))).card=2:=by
    by_cases hl : l b=0
    · rw [lastIncomingSlot_eq_outer τ k l b hl,outerSlot_circle]
      exact hOuter u
    · rw [lastIncomingSlot_eq_last_gram τ k l b hl,gramEdgeRightSlot_circle]
      exact hGramC _ u
  obtain ⟨g,hgb,hgR,π,hπ⟩:=generated_normal_root_incoming_port_pair
    τ k l S C A D i j W hshape hanchor b hk hij hD hR hC hroot huncut hin
  have hp (u : Fin 2) : W.val.val (walkIncomingAt τ k l b (l b) (Nat.le_refl _) u)=
      walkIncomingAt τ k l g (l g) (Nat.le_refl _) (π u):=by
    rw [walkIncomingAt_last,walkIncomingAt_last]
    exact hπ u
  obtain ⟨hlen,ρ,hρ⟩:=normal_backward_walk_outer_pair τ k l S C A D i j W
    b g hgb.symm hFreeR hGramC hOuter hij hD (l b) (l g) (Nat.le_refl _) (Nat.le_refl _) π hp
  refine ⟨g,hgb,hlen,ρ,hρ,?_⟩
  intro u
  have hc:=pretraceCircleSetoid_mate τ k l W.val (outerSlot τ k l b u)
  rw [hρ u,outerSlot_circle,outerSlot_circle] at hc
  rcases (pretrace_outer_pair_iff τ k l hshape W.val (b,u) (g,ρ u)).mp
      ((pretraceCircleSetoid τ k l W.val).symm hc) with he|he
  · exact False.elim (hgb (congrArg Prod.fst he))
  · exact he.symm
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
