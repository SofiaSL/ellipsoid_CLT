import graph.vertical.root.pair.row.join_jacket
import graph.vertical.root.pair.exact_cut_mark_ledger

/-!
# Endcap unique h2

This module collects the following parts, each in its own section:

- `incidence`: Actual incidence transport on a two-old-row numerical sample fiber
- `adjacency`: Normal numerical fibers preserve the actual source incidence graph
- `endcap_unique_h2`: A genuine normal free endcap has exactly its active marked H₂ factor
-/

/-! ## `incidence` -/

section

/-! # Actual incidence transport on a two-old-row numerical sample fiber

The normality condition specifies the literal numerical sample fiber, not
any desired mate images. Actual Wick color exclusion and source injection
force all row slots onto its other old row. Coordinate injection then fixes
the other factor; involutivity gives exact original incidence multiplicities.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairWick
open InitialWrapHermite

variable {B : Type*} {d m : ℕ}

abbrev OldRow (τ : B→ FramedShape):=Σb : B,Fin (τ b).squares

def oldRowPhysical (τ : B→ FramedShape) (a : OldRow τ) : PhysicalRow τ:=⟨a.1,a.2.succ⟩

/-- This is a property of the actual sample-label fiber. Root rows are
excluded by the statement that its only members are these two old rows. -/
structure TwoOldRowFiber (τ : B→ FramedShape)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (a b : OldRow τ) : Prop where
  sameLabel : physicalRowLabel τ S (oldRowPhysical τ a)=physicalRowLabel τ S (oldRowPhysical τ b)
  distinct : a≠b
  cover : ∀x : PhysicalRow τ,
    physicalRowLabel τ S x=physicalRowLabel τ S (oldRowPhysical τ a)→
      x=oldRowPhysical τ a ∨ x=oldRowPhysical τ b

theorem TwoOldRowFiber.symm {τ : B→ FramedShape}
    {S : ∀b,Fin ((τ b).squares+1)↪Fin m} {a b : OldRow τ}
    (h : TwoOldRowFiber τ S a b) : TwoOldRowFiber τ S b a where
  sameLabel:=h.sameLabel.symm
  distinct:=Ne.symm h.distinct
  cover x hx:=by
    rcases h.cover x (hx.trans h.sameLabel.symm) with hx | hx
    · exact Or.inr hx
    · exact Or.inl hx

/-- All actual mates on this row enter the other physical old row. -/
theorem old_row_mate_of_twoOldFiber (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (a b : OldRow τ) (h : TwoOldRowFiber τ S a b) (u : OldRowSlots (τ a.1) a.2) :
    factorPhysicalRow τ (W.val.val (oldSlot τ k a.1 a.2 u)).1=oldRowPhysical τ b := by
  have hs : physicalRowLabel τ S (factorPhysicalRow τ (W.val.val (oldSlot τ k a.1 a.2 u)).1)=
      physicalRowLabel τ S (oldRowPhysical τ a) := by
    exact (physicalRowLabel_factor τ S C i j _).trans
      (congrArg Prod.fst (W.property (oldSlot τ k a.1 a.2 u)))
  rcases h.cover _ hs with he | he
  · have hc:=congrArg Sigma.fst he
    have hn:=old_slot_mate_external τ k S C i j W a.1 a.2 u
    exact False.elim (hn (by simpa only [factorPhysicalRow_copy,oldRowPhysical] using hc))
  · exact he

def oldFactor (τ : B→ FramedShape) (a : OldRow τ) (c : Fin ((τ a.1).interior+2)) :
    ProductFactor τ:=⟨a.1,Sum.inl (a.2,c)⟩

/-- Actual normal row transport fixes each original factor as soon as the
numeric target column is specified; no local permutation is supplied. -/
theorem old_factor_mate_of_twoOldFiber (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (a b : OldRow τ) (h : TwoOldRowFiber τ S a b)
    (c : Fin ((τ a.1).interior+2)) (c' : Fin ((τ b.1).interior+2))
    (hcoord : (C a.1) c.succ.succ=(C b.1) c'.succ.succ)
    (r : Fin ((τ a.1).edge a.2 c)) :
    (W.val.val (oldSlot τ k a.1 a.2 ⟨c,r⟩)).1=oldFactor τ b c' := by
  have hr:=old_row_mate_of_twoOldFiber τ k S C i j W a b h ⟨c,r⟩
  have hc:=congrArg Prod.snd (W.property (oldSlot τ k a.1 a.2 ⟨c,r⟩))
  rcases hm : W.val.val (oldSlot τ k a.1 a.2 ⟨c,r⟩) with ⟨⟨b',f⟩,z⟩
  rw [hm] at hr hc
  have hb:=congrArg Sigma.fst hr
  simp only [factorPhysicalRow_copy,oldRowPhysical] at hb
  change b'=b.1 at hb
  subst b'
  cases f with
  | inr v=>
    have hv:=congrArg (fun x : PhysicalRow τ=>x.2.val) hr
    change 0=b.2.val+1 at hv
    omega
  | inl f=>
    rcases f with ⟨q',u⟩
    have hq:=congrArg (fun x : PhysicalRow τ=>x.2.val) hr
    change q'.val+1=b.2.val+1 at hq
    have hq' : q'=b.2:=Fin.ext (by omega)
    subst q'
    change (C b.1) u.succ.succ=(C a.1) c.succ.succ at hc
    have hu:=congrArg Fin.val ((C b.1).injective (hc.trans hcoord))
    change u.val+1+1=c'.val+1+1 at hu
    have hu' : u=c':=Fin.ext (by omega)
    subst u
    rfl

private theorem globalSlot_ext {τ : B→ FramedShape} {k : B→ Fin 3}
    (x y : GlobalSlots (productDegree τ k)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨x,r⟩
  rcases y with ⟨y,s⟩
  change x=y at hf
  subst y
  have hrs : r=s:=Fin.ext hv
  subst s
  rfl

noncomputable def normalIncidenceOrdinalMap (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (a b : OldRow τ) (h : TwoOldRowFiber τ S a b)
    (c : Fin ((τ a.1).interior+2)) (c' : Fin ((τ b.1).interior+2))
    (hcoord : (C a.1) c.succ.succ=(C b.1) c'.succ.succ) :
    Fin ((τ a.1).edge a.2 c)→ Fin ((τ b.1).edge b.2 c') := fun r=>
  ⟨(W.val.val (oldSlot τ k a.1 a.2 ⟨c,r⟩)).2.val,by
    have hd:=congrArg (productDegree τ k)
      (old_factor_mate_of_twoOldFiber τ k S C i j W a b h c c' hcoord r)
    exact lt_of_lt_of_eq (W.val.val (oldSlot τ k a.1 a.2 ⟨c,r⟩)).2.isLt hd⟩

theorem normalIncidenceOrdinalMap_injective (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (a b : OldRow τ) (h : TwoOldRowFiber τ S a b)
    (c : Fin ((τ a.1).interior+2)) (c' : Fin ((τ b.1).interior+2))
    (hcoord : (C a.1) c.succ.succ=(C b.1) c'.succ.succ) :
    Function.Injective (normalIncidenceOrdinalMap τ k S C i j W a b h c c' hcoord) := by
  intro r s hrs
  have hv:=congrArg Fin.val hrs
  have hf:=(old_factor_mate_of_twoOldFiber τ k S C i j W a b h c c' hcoord r).trans
    (old_factor_mate_of_twoOldFiber τ k S C i j W a b h c c' hcoord s).symm
  have hw:=globalSlot_ext _ _ hf hv
  have hs:=(W.val.val).injective hw
  exact Fin.ext (congrArg (fun x : GlobalSlots (productDegree τ k)=>x.2.val) hs)

/-- Original incidence multiplicities agree, by the actual Wick involution. -/
theorem normal_old_incidence_eq (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (a b : OldRow τ) (h : TwoOldRowFiber τ S a b)
    (c : Fin ((τ a.1).interior+2)) (c' : Fin ((τ b.1).interior+2))
    (hcoord : (C a.1) c.succ.succ=(C b.1) c'.succ.succ) :
    (τ a.1).edge a.2 c=(τ b.1).edge b.2 c' := by
  have hle:=Fintype.card_le_of_injective
    (normalIncidenceOrdinalMap τ k S C i j W a b h c c' hcoord)
    (normalIncidenceOrdinalMap_injective τ k S C i j W a b h c c' hcoord)
  have hge:=Fintype.card_le_of_injective
    (normalIncidenceOrdinalMap τ k S C i j W b a h.symm c' c hcoord.symm)
    (normalIncidenceOrdinalMap_injective τ k S C i j W b a h.symm c' c hcoord.symm)
  simp only [Fintype.card_fin] at hle hge
  omega

end EllipsoidFitting.Graph.VerticalRootPairWick

end

/-! ## `adjacency` -/

section

/-! # Normal numerical fibers preserve the actual source incidence graph

A two-old-circle coordinate fiber, together with two-old-row sample fibers,
forces the target of every genuine positive incidence. This derives physical
adjacency and a common target copy from the original Wick involution. No
component isomorphism or target-copy consistency is supplied as a premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairWick
open InitialWrapHermite

variable {B : Type*} {d m : ℕ}

abbrev OldCircle (τ : B→ FramedShape):=Σb : B,Fin ((τ b).interior+2)

def oldCircleLabel (τ : B→ FramedShape)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (c : OldCircle τ) : Fin d:=
  (C c.1) c.2.succ.succ

structure TwoOldCircleFiber (τ : B→ FramedShape)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (c c' : OldCircle τ) : Prop where
  sameLabel : oldCircleLabel τ C c=oldCircleLabel τ C c'
  distinct : c≠c'
  cover : ∀u : OldCircle τ,oldCircleLabel τ C u=oldCircleLabel τ C c→ u=c ∨ u=c'

theorem TwoOldCircleFiber.symm {τ : B→ FramedShape}
    {C : ∀b,Fin ((τ b).interior+4)↪Fin d} {c c' : OldCircle τ}
    (h : TwoOldCircleFiber τ C c c') : TwoOldCircleFiber τ C c' c where
  sameLabel:=h.sameLabel.symm
  distinct:=Ne.symm h.distinct
  cover u hu:=by
    rcases h.cover u (hu.trans h.sameLabel.symm) with h' | h'
    · exact Or.inr h'
    · exact Or.inl h'

def OldIncident (τ : B→ FramedShape) (a : OldRow τ) (c : OldCircle τ) : Prop:=
  ∃(b : B) (q : Fin (τ b).squares) (u : Fin ((τ b).interior+2)),
    a=⟨b,q⟩ ∧ c=⟨b,u⟩ ∧ 0<(τ b).edge q u

theorem OldIncident.same_copy {τ : B→ FramedShape} {a : OldRow τ} {c : OldCircle τ}
    (h : OldIncident τ a c) : a.1=c.1 := by
  rcases h with ⟨b,q,u,rfl,rfl,_⟩
  rfl

private theorem oldRowPhysical_injective (τ : B→ FramedShape) :
    Function.Injective (oldRowPhysical τ) := by
  rintro ⟨a,q⟩ ⟨b,r⟩ h
  have hab:=congrArg Sigma.fst h
  change a=b at hab
  subst b
  have hv:=congrArg (fun x : PhysicalRow τ=>x.2.val) h
  change q.val+1=r.val+1 at hv
  have hqr : q=r:=Fin.ext (by omega)
  subst r
  rfl

/-- The paired normal vertices are actually adjacent in the original source,
with a positive original Hermite incidence witnessed by the real mate slot. -/
theorem normal_old_incident_maps (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (a a' : OldRow τ) (c c' : OldCircle τ)
    (ha : TwoOldRowFiber τ S a a') (hc : TwoOldCircleFiber τ C c c')
    (hinc : OldIncident τ a c) : OldIncident τ a' c' := by
  rcases hinc with ⟨b,q,u,rfl,rfl,hpos⟩
  let r : Fin ((τ b).edge q u):=⟨0,hpos⟩
  have hrow:=old_row_mate_of_twoOldFiber τ k S C i j W ⟨b,q⟩ a' ha ⟨u,r⟩
  have hcoord:=congrArg Prod.snd (W.property (oldSlot τ k b q ⟨u,r⟩))
  have hcopy:=old_slot_mate_external τ k S C i j W b q ⟨u,r⟩
  rcases hm : W.val.val (oldSlot τ k b q ⟨u,r⟩) with ⟨⟨b',f⟩,z⟩
  rw [hm] at hrow hcoord hcopy
  change b'≠b at hcopy
  cases f with
  | inr v=>
    have hv:=congrArg (fun x : PhysicalRow τ=>x.2.val) hrow
    change 0=a'.2.val+1 at hv
    omega
  | inl f=>
    rcases f with ⟨q',u'⟩
    have hrow' : (⟨b',q'⟩ : OldRow τ)=a' := oldRowPhysical_injective τ hrow
    have hlabel : oldCircleLabel τ C ⟨b',u'⟩=oldCircleLabel τ C ⟨b,u⟩:=hcoord
    rcases hc.cover ⟨b',u'⟩ hlabel with he | he
    · exact False.elim (hcopy (congrArg Sigma.fst he))
    · refine ⟨b',q',u',hrow'.symm,he.symm,?_⟩
      have hz:=z.isLt
      change z.val<(τ b').edge q' u' at hz
      omega

/-- One actual normal incidence already fixes the common destination copy. -/
theorem normal_old_incident_partner_copy (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (a a' : OldRow τ) (c c' : OldCircle τ)
    (ha : TwoOldRowFiber τ S a a') (hc : TwoOldCircleFiber τ C c c')
    (hinc : OldIncident τ a c) : a'.1=c'.1 :=
  (normal_old_incident_maps τ k S C i j W a a' c c' ha hc hinc).same_copy

/-- Adjacent source rows cannot independently choose different destination
copies along a normal coordinate fiber. -/
theorem normal_adjacent_rows_partner_copy (τ : B→ FramedShape) (k : B→ Fin 3)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m)
    (C : ∀b,Fin ((τ b).interior+4)↪Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k) (productCoordinate τ S C i j))
    (a a' b b' : OldRow τ) (c c' : OldCircle τ)
    (ha : TwoOldRowFiber τ S a a') (hb : TwoOldRowFiber τ S b b')
    (hc : TwoOldCircleFiber τ C c c')
    (hac : OldIncident τ a c) (hbc : OldIncident τ b c) : a'.1=b'.1 :=
  (normal_old_incident_partner_copy τ k S C i j W a a' c c' ha hc hac).trans
    (normal_old_incident_partner_copy τ k S C i j W b b' c c' hb hc hbc).symm

end EllipsoidFitting.Graph.VerticalRootPairWick

end

/-! ## `endcap_unique_h2` -/

section

/-! # A genuine normal free endcap has exactly its active marked H₂ factor

The two actual row representatives are the last edge's outgoing free
position and the anchored root. Every degree-two factor lies at a protected
physical row. The outgoing free position is not protected, so all genuine
H₂ factors in this generated row class are at the root. In a nonzero sector
that factor is exactly the one active original mark.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

 theorem degree_two_factor_row_protected (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (f : ProductFactor τ l) (hf : productDegree τ k l f=2) : IsProtectedPhysicalRow τ l (factorRow τ l f) := by
  obtain ⟨⟨b,c⟩,hc⟩:=degree_two_factor_has_source_circle τ k l f hf
  obtain ⟨x,hx⟩:=exists_protectedSourceFactor_of_circle τ l f b c hc
  refine ⟨b,protectedFactorRowIndex (τ b) x,?_⟩
  rw [←hx]
  exact (protectedSourceFactor_row τ l b x).symm

 theorem normalLastRoot_row_class_cover
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (b : B) (e : Fin (l b)) (u : Fin 2)
    (helast : e.val+1=l b)
    (hnormal : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=
      ghostRootClass τ l k P b}=2)
    (huncut : ¬HasCircleRowCut τ l k P
      (Quotient.mk (pretraceCircleSetoid τ k l P) (Sum.inr (Sum.inr ⟨b,e,u⟩))))
    (hc : Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨b,e.succ⟩)=ghostRootClass τ l k P b)
    (r : PhysicalRow τ l) (hr : Quotient.mk (generatedRowSetoid τ k l P) r=ghostRootClass τ l k P b) :
    r=Sum.inr ⟨b,Fin.last (l b)⟩ ∨r=Sum.inr ⟨b,e.castSucc⟩ := by
  let R:=ghostRootClass τ l k P b
  let F:={r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=R}
  have hl : Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨b,e.castSucc⟩)=R:=
    (uncutGramCircle_endpoint_row_eq τ l k hshape P b e u huncut).trans hc
  let a0 : F:=⟨Sum.inr ⟨b,Fin.last (l b)⟩,rfl⟩
  let a1 : F:=⟨Sum.inr ⟨b,e.castSucc⟩,hl⟩
  have hn : a1≠a0:=by
    intro he
    have hv:=congrArg (fun x : F=>match x.val with | Sum.inl _=>0 | Sum.inr x=>x.2.val) he
    change e.val=l b at hv
    have hh:=e.isLt
    omega
  obtain ⟨v,hv,hu⟩:=(Nat.card_eq_two_iff' a0).mp hnormal
  let a : F:=⟨r,hr⟩
  by_cases he : a=a0
  · exact Or.inl (congrArg Subtype.val he)
  · exact Or.inr (congrArg Subtype.val ((hu a he).trans (hu a1 hn).symm))

 theorem normalLastRoot_degree_two_factor_eq_active
    (τ : B→ FramedShape) (l : B→ℕ) (k : B→ Fin 3)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ k l)
    (b : B) (hk : k b≠0) (e : Fin (l b)) (u : Fin 2)
    (helast : e.val+1=l b)
    (hnormal : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=
      ghostRootClass τ l k P b}=2)
    (huncut : ¬HasCircleRowCut τ l k P
      (Quotient.mk (pretraceCircleSetoid τ k l P) (Sum.inr (Sum.inr ⟨b,e,u⟩))))
    (f : ProductFactor τ l) (hf : productDegree τ k l f=2)
    (hr : Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l f)=ghostRootClass τ l k P b) :
    f=NormalMarkedGram.markFactor τ l b (activeMarkedPort k b) := by
  have hc : Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨b,e.succ⟩)=ghostRootClass τ l k P b:=by
    have he : e.succ=Fin.last (l b):=Fin.ext helast
    rw [he]
    rfl
  rcases normalLastRoot_row_class_cover τ l k hshape P b e u helast hnormal huncut hc (factorRow τ l f) hr with hroot|hfree
  · exact nonzeroRoot_degree_two_factor_eq_activeMark τ l k b hk f hf hroot
  · have hp:=degree_two_factor_row_protected τ l k f hf
    rw [hfree] at hp
    exact (freeOutgoingRow_not_protected τ l b e hp).elim

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
