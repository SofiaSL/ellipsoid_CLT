import graph.vertical.root.pair.gram.generated_kernels
import graph.vertical.root.pair.stem.receivers

/-! # Full actual row-slot transport on a surviving normal stem row

The source's four slots inject by the genuine Wick involution into its
derived receiver row. Every allowed source-backbone or free-Gram receiver
has four original slots, so the injection is a bijection. Reverse mates
are recovered by involutivity. No row-closure or local decoder premise is
introduced.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite

variable {B : Type*}

abbrev PhysicalRowSlots (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (a : PhysicalRow τ l):=
  {z : GlobalSlots (productDegree τ k l) // factorRow τ l z.1=a}

private def sourceColumnCode (τ : B→ FramedShape) (l : B→ℕ) : ProductFactor τ l→ℕ:=
  fun f=>match f with
    | ⟨_,Sum.inl (Sum.inl x)⟩=>x.2.val
    | _=>0

theorem sourceSlot_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (τ b).squares) : Function.Injective (sourceSlot τ k l b q) := by
  intro u v h
  rcases u with ⟨c,r⟩
  rcases v with ⟨c',s⟩
  have hc:=congrArg (fun z : GlobalSlots (productDegree τ k l)=>sourceColumnCode τ l z.1) h
  change c.val=c'.val at hc
  have hcc : c=c':=Fin.ext hc
  subst c'
  have hv:=congrArg (fun z : GlobalSlots (productDegree τ k l)=>z.2.val) h
  change r.val=s.val at hv
  have hrs : r=s:=Fin.ext hv
  subst s
  rfl

theorem sourceSlot_covers (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (τ b).squares) (z : PhysicalRowSlots τ k l (Sum.inl ⟨b,q⟩)) :
    ∃u : SourceRowSlots (τ b) q,sourceSlot τ k l b q u=z.val := by
  have hr:=z.property
  have hb:=congrArg (physicalRowCopy τ l) hr
  rw [physicalRowCopy_factorRow] at hb
  rcases z with ⟨⟨⟨b',f⟩,r⟩,hz⟩
  change b'=b at hb
  subst b'
  cases f with
  | inr x=>
    change (Sum.inr _ : PhysicalRow τ l)=Sum.inl _ at hr
    cases hr
  | inl f=>
    cases f with
    | inr u=>
      change (Sum.inr _ : PhysicalRow τ l)=Sum.inl _ at hr
      cases hr
    | inl x=>
      rcases x with ⟨q',c⟩
      have hq:=congrArg (fun x : SourceRows τ=>x.2.val) (Sum.inl.inj hr)
      change q'.val=q.val at hq
      have he : q'=q:=Fin.ext hq
      subst q'
      exact ⟨⟨c,r⟩,rfl⟩

noncomputable def sourceRowSlotsEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (τ b).squares) :
    SourceRowSlots (τ b) q≃PhysicalRowSlots τ k l (Sum.inl ⟨b,q⟩):=
  Equiv.ofBijective (fun u=>⟨sourceSlot τ k l b q u,rfl⟩) (by
    constructor
    · intro u v h
      exact sourceSlot_injective τ k l b q (congrArg Subtype.val h)
    · intro z
      obtain ⟨u,hu⟩:=sourceSlot_covers τ k l b q z
      exact ⟨u,Subtype.ext hu⟩)

theorem sourcePhysicalRowSlots_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (b : B) (q : Fin (τ b).squares) :
    Nat.card (PhysicalRowSlots τ k l (Sum.inl ⟨b,q⟩))=
      ∑c : Fin ((τ b).interior+2),(τ b).edge q c := by
  rw [←Nat.card_congr (sourceRowSlotsEquiv τ k l b q)]
  simp only [SourceRowSlots,Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_fin]

theorem stemReceiverPhysicalSlots_card (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (hrows : ∀b (q : Fin (stemFamily σ r b).squares),
      ∑c : Fin ((stemFamily σ r b).interior+2),(stemFamily σ r b).edge q c=4)
    (a : StemReceiverRow r l) :
    Nat.card (PhysicalRowSlots (stemFamily σ r) k l (stemReceiverPhysical σ r l a))=4 := by
  cases a with
  | inl a=>
    rcases a with ⟨b,q⟩
    exact (sourcePhysicalRowSlots_card (stemFamily σ r) k l b
      (VerticalRepeatedRowSplit.stemBackboneRow (σ b) (r b) q)).trans (hrows b _)
  | inr a=>
    rcases a with ⟨b,q⟩
    exact freeRowSlots_card (stemFamily σ r) k l b q

/-- Actual numerical normality and the original-source cut construct a
complete row-slot equivalence, including all reverse mate identities. -/
theorem exists_normal_stem_row_slot_equiv [Fintype B] {d m : ℕ}
    (σ : B→ FramedShape) (r : B→ℕ) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((stemFamily σ r b).squares+1)↪Fin m)
    (C : ∀b,Fin ((stemFamily σ r b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (W : GlobalNumericPairing (productDegree (stemFamily σ r) k l)
      (productCoordinate (stemFamily σ r) l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hrows : ∀b (q : Fin (stemFamily σ r b).squares),
      ∑c : Fin ((stemFamily σ r b).interior+2),(stemFamily σ r b).edge q c=4)
    (b : B) (q : Fin (stemFamily σ r b).squares)
    (hq : Nat.card {x : PhysicalRow (stemFamily σ r) l //
      rowLabel (stemFamily σ r) l S A x=(S b) q.succ}=2)
    (hprotect : (S b) q.succ∉protectedSourceSampleLabels σ r S) :
    ∃y : StemReceiverRow r l,
      ∃e : SourceRowSlots (stemFamily σ r b) q≃
        PhysicalRowSlots (stemFamily σ r) k l (stemReceiverPhysical σ r l y),
      (∀u,(e u).val=W.val.val (sourceSlot (stemFamily σ r) k l b q u)) ∧
      (∀z,W.val.val z.val=sourceSlot (stemFamily σ r) k l b q (e.symm z)) := by
  obtain ⟨y,hy⟩:=exists_normal_stem_row_receiver σ r k l S C A D i j hanchor W b q hq hprotect
  let f : SourceRowSlots (stemFamily σ r b) q→
      PhysicalRowSlots (stemFamily σ r) k l (stemReceiverPhysical σ r l y):=
    fun u=>⟨W.val.val (sourceSlot (stemFamily σ r) k l b q u),hy u⟩
  have hfinj : Function.Injective f := by
    intro u v h
    have hw:=(W.val.val).injective (congrArg Subtype.val h)
    exact sourceSlot_injective (stemFamily σ r) k l b q hw
  have hcard : Fintype.card (SourceRowSlots (stemFamily σ r b) q)=
      Fintype.card (PhysicalRowSlots (stemFamily σ r) k l (stemReceiverPhysical σ r l y)) := by
    have hs : Nat.card (SourceRowSlots (stemFamily σ r b) q)=4 := by
      simpa only [SourceRowSlots,Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_fin] using hrows b q
    have ht:=stemReceiverPhysicalSlots_card σ r k l hrows y
    have hh:=hs.trans ht.symm
    simpa only [Nat.card_eq_fintype_card] using hh
  let e:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hfinj,hcard⟩)
  refine ⟨y,e,(fun _=>rfl),?_⟩
  intro z
  have he:=congrArg Subtype.val (e.apply_symm_apply z)
  change W.val.val (sourceSlot (stemFamily σ r) k l b q (e.symm z))=z.val at he
  have hh:=congrArg W.val.val he
  rw [W.val.property.1] at hh
  exact hh.symm

end EllipsoidFitting.Graph.VerticalRootPairGramWick
