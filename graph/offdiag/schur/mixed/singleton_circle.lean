import graph.offdiag.schur.free.singleton_loop_mates
import graph.offdiag.schur.protected_singleton_large_pair
import graph.finite.quotient.boundary_merge

/-!
# Singleton circle

This module collects the following parts, each in its own section:

- `singleton_circle_large`: In the actual mixed source, every occupied singleton circle outside a literal one-edge Gram loop pays a genuine large PT slot. Inactive output circles remain explicit empty singleton classes.
- `singleton_circle_count`: Complete singleton-class count at the genuine mixed source. Each occupied class injects into its literal large-PT witness; each empty class uses its actual inactive output copy. All Gaussian slot labe
-/

/-! ## `singleton_circle_large` -/

section

/-! In the actual mixed source, every occupied singleton circle outside
a literal one-edge Gram loop pays a genuine large PT slot. Inactive
output circles remain explicit empty singleton classes. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite InitialRootedWick HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I]

def mixedSourceBoundarySlot (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (u : Fin 2) : GlobalSlots (sectorDegree τ l s):=
  ⟨.inl ⟨b,.inl (.inr u)⟩,⟨0,by change 0<1;omega⟩⟩

 omit [Fintype I] in
 theorem mixedAngularMatching_boundary_pair (τ : I → FramedShape) (l : I → ℕ)
    (s : I → Fin 2) (hshape : ∀ b,ProperHorizontalShape (τ b)) (b : I) (u : Fin 2) :
    (mixedAngularMatching τ l s hshape).val (mixedSourceBoundarySlot τ l s b u)=
      mixedSourceBoundarySlot τ l s b u.rev:=by
  change mixedAngularMate τ l s hshape (mixedSourceBoundarySlot τ l s b u)=_
  apply activeSlotInclusion_injective τ l s
  rw [activeSlotInclusion_mixedAngularMate]
  change (sourceAngularMatching τ l hshape).val (sourceBoundarySlot τ l b u)=
    sourceBoundarySlot τ l b u.rev
  exact sourceAngularMatching_boundary_pair τ l hshape b u

section Actual
variable {d m : ℕ} (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
  (S : ∀ b,Fin (τ b).squares ↪ Fin m) (C : ∀ b,Fin ((τ b).interior+2) ↪ Fin d)
  (A : ∀ b,Fin (l b+1) → Fin m) (D : ∀ b,Fin (l b) → Fin d×Fin d)
  (X : I → Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b => (s b,X b)))
  (hshape : ∀ b,ProperHorizontalShape (τ b)) (hD : ∀ b e,(D b e).1≠(D b e).2)
include S C A D X W hshape hD

 theorem mixed_sourceBoundary_internal_mate_has_largePairSlot
    (b : I) (q : Fin (τ b).squares) (a : VerticalRootPairGramWick.SourceRowSlots (τ b) q) (u : Fin 2)
    (hc : a.1=sourceBoundaryCircle (τ b) u)
    (hmate : W.val.val (sourceRawSlot τ l s b q a)=mixedSourceBoundarySlot τ l s b u) :
    sourceRawSlot τ l s b q a∈largePairSlots
      (rawSlotMatching τ l s W.val) (mixedAngularMatching τ l s hshape):=by
  by_contra hn
  have hPT:=mixedAngular_no_common_mate τ l S C A D (fun b => (s b,X b)) W hshape hD
  have hcomm:=pairMatchings_commute_of_not_mem_largePairSlots
    (rawSlotMatching τ l s W.val) (mixedAngularMatching τ l s hshape) hPT
    (sourceRawSlot τ l s b q a) hn
  change W.val.val ((mixedAngularMatching τ l s hshape).val (sourceRawSlot τ l s b q a))=
    (mixedAngularMatching τ l s hshape).val (W.val.val (sourceRawSlot τ l s b q a)) at hcomm
  rw [hmate,mixedAngularMatching_boundary_pair] at hcomm
  have hr : factorRow τ l ((mixedAngularMatching τ l s hshape).val
      (sourceRawSlot τ l s b q a)).1=.inl ⟨b,q⟩:=mixedAngularMatching_row τ l s hshape _
  obtain ⟨v,hv⟩:=sourceRawSlot_covers τ l s b q
    ⟨(mixedAngularMatching τ l s hshape).val (sourceRawSlot τ l s b q a),hr⟩
  have hmatev : W.val.val (sourceRawSlot τ l s b q v)=mixedSourceBoundarySlot τ l s b u.rev:=
    (congrArg W.val.val hv).trans hcomm
  have hcoord:=congrArg Prod.snd (W.property (sourceRawSlot τ l s b q v))
  rw [hmatev] at hcoord
  change C b (sourceBoundaryCircle (τ b) u.rev)=C b v.1 at hcoord
  have hcol : sourceBoundaryCircle (τ b) u.rev=v.1:=(C b).injective hcoord
  have hp : 0<(τ b).edge q (sourceBoundaryCircle (τ b) u):=by
    have h : 0<(τ b).edge q a.1:=Nat.zero_lt_of_lt a.2.isLt
    exact h.trans_eq (congrArg (fun c : Fin ((τ b).interior+2) => (τ b).edge q c) hc)
  have hp' : 0<(τ b).edge q (sourceBoundaryCircle (τ b) u.rev):=by
    have h : 0<(τ b).edge q v.1:=Nat.zero_lt_of_lt v.2.isLt
    exact h.trans_eq (congrArg (fun c : Fin ((τ b).interior+2) => (τ b).edge q c) hcol.symm)
  have hboth : 0<(τ b).edge q 0 ∧0<(τ b).edge q 1:=by
    fin_cases u
    · exact ⟨hp,hp'⟩
    · exact ⟨hp',hp⟩
  rcases ChildTransport.row_endpoint_nonincidence (hshape b) q with hzero|hone <;> omega

 theorem mixed_singleton_source_circle_has_largePairSlot
    (b : I) (c : Fin ((τ b).interior+2))
    (hc : ∀ a : Circle τ l,(circleSetoid τ l s W.val).r a (.inl ⟨b,c⟩) → a=.inl ⟨b,c⟩) :
    ∃ z : GlobalSlots (sectorDegree τ l s),factorCircle τ l z.1=.inl ⟨b,c⟩ ∧
      z∈largePairSlots (rawSlotMatching τ l s W.val) (mixedAngularMatching τ l s hshape):=by
  have hcard : 0< Fintype.card (SourceCircleSlots (τ b) c):=by
    rw [sourceCircleSlots_card_column,horizontal_source_regularColumns (hshape b),ite_eq_left c.isLt]
    split_ifs <;> omega
  obtain ⟨⟨q,t⟩⟩:=Fintype.card_pos_iff.mp hcard
  let a : VerticalRootPairGramWick.SourceRowSlots (τ b) q:=⟨c,t⟩
  let z:=sourceRawSlot τ l s b q a
  have hz : factorCircle τ l z.1=.inl ⟨b,c⟩:=rfl
  have hp : factorCircle τ l (W.val.val z).1=.inl ⟨b,c⟩:=hc _ (circleSetoid_mate τ l s W.val z)
  obtain ⟨v,hv⟩:=sourcePhysicalCircleSlot_covers τ l s b c (W.val.val z) hp
  cases v with
  | inl v=>
    have hrow:=congrArg Prod.fst (W.property z)
    rw [←hv] at hrow
    change S b v.1=S b q at hrow
    have hq : v.1=q:=(S b).injective hrow
    have hf : (W.val.val z).1=z.1:=by
      rw [←hv]
      apply congrArg (fun r : Fin (τ b).squares => (Sum.inl ⟨b,Sum.inl (Sum.inl (r,c))⟩ : Factor τ l))
      exact hq
    exact (W.val.property.2 z hf).elim
  | inr v=>
    have hm : W.val.val (sourceRawSlot τ l s b q a)=mixedSourceBoundarySlot τ l s b v.val:=hv.symm
    exact ⟨z,hz,mixed_sourceBoundary_internal_mate_has_largePairSlot
      τ l s S C A D X W hshape hD b q a v.val v.property.symm hm⟩

 theorem mixed_occupied_singleton_circle_has_largePairSlot
    (hloop : ∀ b (e : Fin (l b)),¬GramInternalLoop τ l s W.val b e)
    (c : Circle τ l)
    (hc : ∀ a : Circle τ l,(circleSetoid τ l s W.val).r a c → a=c)
    (hocc : ∀ b,s b≠0 → c≠Sum.inr (Sum.inr b)) :
    ∃ z : GlobalSlots (sectorDegree τ l s),factorCircle τ l z.1=c ∧
      z∈largePairSlots (rawSlotMatching τ l s W.val) (mixedAngularMatching τ l s hshape):=by
  cases c with
  | inl c=>exact mixed_singleton_source_circle_has_largePairSlot τ l s S C A D X W hshape hD c.1 c.2 hc
  | inr c=>cases c with
    | inl c=>
      refine ⟨gramCircleSlot τ l s c.1 c.2.1 c.2.2 0,gramCircleSlot_circle τ l s _ _ _ _,?_⟩
      exact singleton_nonloop_gram_circle_has_largePairSlot τ l s hshape W.val
        (mixedAngular_no_common_mate τ l S C A D (fun b => (s b,X b)) W hshape hD)
        c.1 c.2.1 c.2.2 hc (hloop c.1 c.2.1)
    | inr b=>
      have hb : s b=0:=by by_contra hn;exact hocc b hn rfl
      obtain ⟨a,hne,ha⟩:=active_root_circle_class_not_singleton τ l s W.val b hb
      exact (hne (hc a ha)).elim

end Actual
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `singleton_circle_count` -/

section

/-! Complete singleton-class count at the genuine mixed source. Each
occupied class injects into its literal large-PT witness; each empty
class uses its actual inactive output copy. All Gaussian slot labels and
inactive ghost circles are retained. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I]

noncomputable local instance mixedSingletonCountQuotientFintype {V : Type*} [Finite V]
    (r : Setoid V) : Fintype (Quotient r):=Fintype.ofFinite _

 theorem mixed_singletonCircles_card_le_largePairSlots_add_inactive {d m : ℕ}
    (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (S : ∀ b,Fin (τ b).squares ↪ Fin m) (C : ∀ b,Fin ((τ b).interior+2) ↪ Fin d)
    (A : ∀ b,Fin (l b+1) → Fin m) (D : ∀ b,Fin (l b) → Fin d×Fin d)
    (X : I → Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b => (s b,X b)))
    (hshape : ∀ b,ProperHorizontalShape (τ b)) (hD : ∀ b e,(D b e).1≠(D b e).2)
    (hloop : ∀ b (e : Fin (l b)),¬GramInternalLoop τ l s W.val b e) :
    (quotientSingletonClasses (circleSetoid τ l s W.val)).card≤
      (largePairSlots (rawSlotMatching τ l s W.val) (mixedAngularMatching τ l s hshape)).card+
        Nat.card {b : I //s b≠0}:=by
  let r:=circleSetoid τ l s W.val
  let L:=largePairSlots (rawSlotMatching τ l s W.val) (mixedAngularMatching τ l s hshape)
  let Q:={q : Quotient r //q∈quotientSingletonClasses r}
  let Z:={z : GlobalSlots (sectorDegree τ l s) //z∈L} ⊕ {b : I //s b≠0}
  let anchor : Z → Quotient r:=Sum.elim
    (fun z => Quotient.mk r (factorCircle τ l z.val.1))
    (fun b => Quotient.mk r (Sum.inr (Sum.inr b.val)))
  have ha (q : Q) : ∃ z : Z,anchor z=q.val:=by
    have hs : (quotientPhysicalSupport r q.val).card=1:=(Finset.mem_filter.mp q.property).2
    have hc : ∀ c : Circle τ l,r.r c q.val.out → c=q.val.out:=
      (quotientPhysicalSupport_card_one_iff r q.val.out).mp (by rw [Quotient.out_eq];exact hs)
    by_cases hg : ∃ b : I,s b≠0 ∧q.val.out=Sum.inr (Sum.inr b)
    · obtain ⟨b,hb,he⟩:=hg
      refine ⟨Sum.inr ⟨b,hb⟩,?_⟩
      change Quotient.mk r (Sum.inr (Sum.inr b))=q.val
      rw [←he]
      exact Quotient.out_eq q.val
    · obtain ⟨z,hz,hl⟩:=mixed_occupied_singleton_circle_has_largePairSlot
        τ l s S C A D X W hshape hD hloop q.val.out hc
        (fun b hb he => hg ⟨b,hb,he⟩)
      refine ⟨Sum.inl ⟨z,hl⟩,?_⟩
      change Quotient.mk r (factorCircle τ l z.1)=q.val
      rw [hz]
      exact Quotient.out_eq q.val
  let enc : Q → Z:=fun q => Classical.choose (ha q)
  have hi : Function.Injective enc:=by
    intro q t he
    apply Subtype.ext
    exact (Classical.choose_spec (ha q)).symm.trans
      ((congrArg anchor he).trans (Classical.choose_spec (ha t)))
  have hcard:=Nat.card_le_card_of_injective enc hi
  change Nat.card Q≤ Nat.card Z at hcard
  have hQ : Nat.card Q=(quotientSingletonClasses r).card:=by
    simp only [Q,Nat.card_eq_fintype_card,Fintype.card_coe]
  have hZ : Nat.card Z=L.card+Nat.card {b : I //s b≠0}:=by
    rw [Nat.card_sum]
    congr 1
    simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [hQ,hZ] at hcard
  exact hcard

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
