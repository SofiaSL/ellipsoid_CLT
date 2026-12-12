import graph.offdiag.schur.source.two_h2_circles
import graph.offdiag.schur.h2

/-!
# H2 factor alignment

This module collects the following parts, each in its own section:

- `circle_crossing`: A nontrivial generated physical-circle class forces actual crossing
- `h2_factor_alignment`: True H₂ factor alignment outside the computed normal-row anomalies
-/

/-! ## `circle_crossing` -/

section

/-! # A nontrivial generated physical-circle class forces actual crossing

Every physical circle has exactly two original slots. If one real mate
edge stayed in that circle, involution would consume both ports there;
the whole generated circle class would then be singleton. Thus a genuine
generated-normal circle needs no supplied entering or crossing mate.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I]

omit [Fintype I] in
/-- Both original ports are consumed by an internal matching edge. -/
theorem two_slot_circle_internal_mate_forces_closed
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (c : Circle τ l)
    (hcard : Nat.card {z : GlobalSlots (sectorDegree τ l s) // factorCircle τ l z.1=c}=2)
    (z : GlobalSlots (sectorDegree τ l s)) (hz : factorCircle τ l z.1=c)
    (hp : factorCircle τ l (P.val z).1=c) :
    ∀w : GlobalSlots (sectorDegree τ l s),factorCircle τ l w.1=c→
      factorCircle τ l (P.val w).1=c:=by
  let z0 : {w : GlobalSlots (sectorDegree τ l s) // factorCircle τ l w.1=c}:=⟨z,hz⟩
  let z1 : {w : GlobalSlots (sectorDegree τ l s) // factorCircle τ l w.1=c}:=⟨P.val z,hp⟩
  have hn : z1≠z0:=by
    intro h
    exact P.property.2 z (congrArg Sigma.fst (congrArg Subtype.val h))
  obtain ⟨u,hu,hunique⟩:=(Nat.card_eq_two_iff' z0).mp hcard
  intro w hw
  let w0 : {w : GlobalSlots (sectorDegree τ l s) // factorCircle τ l w.1=c}:=⟨w,hw⟩
  by_cases he : w0=z0
  · have he' : w=z:=congrArg Subtype.val he
    rw [he']
    exact hp
  · have he' : w0=z1:=(hunique w0 he).trans (hunique z1 hn).symm
    have he'' : w=P.val z:=congrArg Subtype.val he'
    rw [he'',P.property.1]
    exact hz

omit [Fintype I] in
/-- The indicator of a fully closed physical circle is invariant under
all original generated-mate edges. -/
theorem circleSetoid_preserves_closed_circle
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (c : Circle τ l)
    (hclosed : ∀w : GlobalSlots (sectorDegree τ l s),factorCircle τ l w.1=c→
      factorCircle τ l (P.val w).1=c) :
    circleSetoid τ l s P≤ Setoid.ker (fun q : Circle τ l=>q=c):=by
  apply Setoid.eqvGen_le
  intro i j h
  cases h with
  | mate w=>
    apply propext
    constructor
    · intro hw
      have hh:=hclosed (P.val w) hw
      rw [P.property.1] at hh
      exact hh
    · exact hclosed w

omit [Fintype I] in
/-- This uses an actual second generated physical circle, not a supplied
crossing edge or a numerical label equality. -/
theorem physicalCircle_mate_ne_of_class_nontrivial
    (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l (fun _=>0))
    (c c' : Circle τ l) (hne : c'≠c) (hrel : (circleSetoid τ l (fun _=>0) P).r c' c)
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) (hz : factorCircle τ l z.1=c) :
    factorCircle τ l (P.val z).1≠c:=by
  intro hp
  have hclosed:=two_slot_circle_internal_mate_forces_closed τ l (fun _=>0) P c
    (physicalCircleFiber_card_two τ l hshape c) z hz hp
  have he:=circleSetoid_preserves_closed_circle τ l (fun _=>0) P c hclosed hrel
  exact hne ((Iff.of_eq he).mpr rfl)

noncomputable def generatedPhysicalCircleSupport
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
    (c : Circle τ l) : Finset (Circle τ l):=
  Finset.univ.filter (fun t=>Quotient.mk (circleSetoid τ l s P) t=Quotient.mk _ c)

/-- Generated two-circle normality alone derives the actual crossing
condition for every port, including original source boundary circles. -/
theorem generated_two_circle_class_forces_mate_crossing
    (τ : I→ FramedShape) (l : I→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ l (fun _=>0)) (c : Circle τ l)
    (hnormal : (generatedPhysicalCircleSupport τ l (fun _=>0) P c).card=2)
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) (hz : factorCircle τ l z.1=c) :
    factorCircle τ l (P.val z).1≠c:=by
  have hc : c∈generatedPhysicalCircleSupport τ l (fun _=>0) P c:=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hp : 1<(generatedPhysicalCircleSupport τ l (fun _=>0) P c).card:=by omega
  obtain ⟨c',hc',hne⟩:=Finset.exists_mem_ne hp c
  have hr:=Quotient.exact (Finset.mem_filter.mp hc').2
  exact physicalCircle_mate_ne_of_class_nontrivial τ l hshape P c c' hne hr z hz

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `h2_factor_alignment` -/

section

/-! # True H₂ factor alignment outside the computed normal-row anomalies

The exceptional circles are determined by the actual original matching.
Outside that set, every port of a generated-normal source H₂ factor
lands in the one actual H₂ color at the receiver row. Thus both original
ports have one genuine receiver factor; no factor-address field or local
transition-alignment premise is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type*} [Fintype I] {d m : ℕ}

noncomputable local instance schurH2AlignmentQuotientFintype {α : Type*} [Finite α]
    (r : Setoid α) : Fintype (Quotient r):=Fintype.ofFinite _

 theorem normal_source_h2_nonanomaly_factor_alignment
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (X : I→ Fin d) (W : SchurSourceProductPairing τ l S C A D (fun b=>(0,X b)))
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I)
    (q : Fin (τ b).squares) (c : Fin ((τ b).interior+2)) (h2 : (τ b).edge q c=2)
    (hnormal : Nat.card {r : Row τ l //
      Quotient.mk (rowSetoid τ l (fun _=>0) W.val) r=
        Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl ⟨b,q⟩)}=2)
    (hgood : (Sum.inl (⟨b,c⟩ : SourceCircles τ) : Circle τ l)∉
      normalRowH2AnyH1Anomalies τ l W.val) :
    ∃g : Factor τ l,sectorDegree τ l (fun _=>0) g=2 ∧
      ∀j : Fin ((τ b).edge q c),
        (W.val.val (sourceSlot τ l (fun b=>(0,X b)) b q ⟨c,j⟩)).1=g:=by
  classical
  let x : VerticalDiagonalMixedRootWick.Assignment I d:=fun b=>(0,X b)
  let j0 : Fin ((τ b).edge q c):=⟨0,by omega⟩
  let z (j : Fin ((τ b).edge q c)):=sourceSlot τ l x b q ⟨c,j⟩
  let y (j : Fin ((τ b).edge q c)):=W.val.val (z j)
  let R:=Quotient.mk (rowSetoid τ l (fun _=>0) W.val) (.inl ⟨b,q⟩)
  let V:={r : Row τ l //Quotient.mk (rowSetoid τ l (fun _=>0) W.val) r=R}
  let a0 : V:=⟨.inl ⟨b,q⟩,rfl⟩
  let a (j : Fin ((τ b).edge q c)) : V:=⟨factorRow τ l (y j).1,
    Quotient.sound (rowSetoid_mate τ l (fun _=>0) W.val (z j))⟩
  have hane (j : Fin ((τ b).edge q c)) : a j≠a0:=by
    intro he
    exact source_slot_mate_row_ne τ l S C A D x W b q ⟨c,j⟩ (congrArg Subtype.val he)
  obtain ⟨v,hv,hunique⟩:=(Nat.card_eq_two_iff' a0).mp hnormal
  have hrow (j : Fin ((τ b).edge q c)) :
      factorRow τ l (y j).1=factorRow τ l (y j0).1:=
    congrArg Subtype.val ((hunique (a j) (hane j)).trans (hunique (a j0) (hane j0)).symm)
  have hdeg (j : Fin ((τ b).edge q c)) : sectorDegree τ l (fun _=>0) (y j).1=2:=by
    have hpos:= (y j).2.isLt
    change (y j).2.val< sectorDegree τ l (fun _=>0) (y j).1 at hpos
    have hle:=sectorDegree_le_two_of_proper_source τ l hshape (y j).1
    have hnot : sectorDegree τ l (fun _=>0) (y j).1≠1:=by
      intro he
      apply hgood
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,b,q,c,h2,rfl,hnormal,j,?_⟩
      change sectorDegree τ l (fun _=>0) (y j).1=1
      exact he
    omega
  refine ⟨(y j0).1,hdeg j0,?_⟩
  intro j
  exact sectorDegree_two_factorRow_injective τ l hshape (y j).1 (y j0).1
    (hdeg j) (hdeg j0) (hrow j)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
