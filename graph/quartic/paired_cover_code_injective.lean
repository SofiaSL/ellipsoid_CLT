import graph.seeded_quartic_row_map_count
import graph.matching.fiber_uncut_row_label
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Paired cover code injective

This module collects the following parts, each in its own section:

- `matching_row_extension`: Whole quartic-row extension in the original slot space
- `paired_cover_frontier`: The literal physical-circle frontier of visited rows
- `paired_cover_state`: Genuine paired exploration states with recorded bad-row mates
- `paired_cover_entering_slot`: The computed entering slot of paired exploration
- `paired_cover_port_label`: A computed original port label for every good physical row
- `paired_cover_step_recovery`: One recorded bit recovers both newly visited physical rows
- `paired_cover_code`: A literal paired incidence exploration code
- `paired_cover_code_injective`: The computed paired exploration recovers the original involution
-/

/-! ## `matching_row_extension` -/

section

/-! # Whole quartic-row extension in the original slot space

Only the two selected physical fibers have four slots. Every other row,
including genuine six/eight-slot roots, remains arbitrary. The fiber map
is computed from the actual involution and actual row charts.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
variable {X R : Type*}

noncomputable def quarticRowPortShift (p : QuarticRowPort) : Equiv.Perm QuarticRowPort:=
  Equiv.prodCongr (Equiv.swap (0 : Fin 2) p.1) (Equiv.swap (0 : Fin 2) p.2)

@[simp] theorem quarticRowPortShift_zero (p : QuarticRowPort) : quarticRowPortShift p (0,0)=p:=by
  simp [quarticRowPortShift]

 theorem quarticRowPortShift_flip (p u : QuarticRowPort) :
    quarticRowPortShift p (quarticRowPortFlip u)=quarticRowPortFlip (quarticRowPortShift p u):=by
  rcases p with ⟨a,b⟩
  rcases u with ⟨c,d⟩
  apply Prod.ext
  · rfl
  · fin_cases b <;> fin_cases d <;> simp [quarticRowPortShift,quarticRowPortFlip]

noncomputable def quarticMatchingFiberMap (P : Wick.Pairing (id : X→ X)) (f : X→ R)
    (r s : R) (er : QuarticRowPort≃{x : X //f x=r}) (es : QuarticRowPort≃{x : X //f x=s})
    (hrow : ∀u,f (P.val (er u).val)=s) : Equiv.Perm QuarticRowPort:=
  Equiv.ofBijective (fun u=>es.symm ⟨P.val (er u).val,hrow u⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro u v h
      have he:=congrArg (fun z : QuarticRowPort=>(es z).val) h
      simp only [Equiv.apply_symm_apply] at he
      exact er.injective (Subtype.ext (P.val.injective he)),rfl⟩)

 theorem quarticMatchingFiberMap_original (P : Wick.Pairing (id : X→ X)) (f : X→ R)
    (r s : R) (er : QuarticRowPort≃{x : X //f x=r}) (es : QuarticRowPort≃{x : X //f x=s})
    (hrow : ∀u,f (P.val (er u).val)=s) (u : QuarticRowPort) :
    P.val (er u).val=(es (quarticMatchingFiberMap P f r s er es hrow u)).val:=by
  exact (congrArg Subtype.val (es.apply_symm_apply ⟨P.val (er u).val,hrow u⟩)).symm

 theorem quarticMatchingFiberMap_commutes (P T : Wick.Pairing (id : X→ X)) (f : X→ R)
    (r s : R) (er : QuarticRowPort≃{x : X //f x=r}) (es : QuarticRowPort≃{x : X //f x=s})
    (hrow : ∀u,f (P.val (er u).val)=s)
    (hr : ∀u,(er (quarticRowPortFlip u)).val=T.val (er u).val)
    (hs : ∀u,(es (quarticRowPortFlip u)).val=T.val (es u).val)
    (hPT : ∀u,P.val (T.val (er u).val)=T.val (P.val (er u).val)) :
    ∀u,quarticMatchingFiberMap P f r s er es hrow (quarticRowPortFlip u)=
      quarticRowPortFlip (quarticMatchingFiberMap P f r s er es hrow u):=by
  intro u
  apply es.injective
  apply Subtype.ext
  calc
    (es (quarticMatchingFiberMap P f r s er es hrow (quarticRowPortFlip u))).val=
        P.val (er (quarticRowPortFlip u)).val:=
      (quarticMatchingFiberMap_original P f r s er es hrow _).symm
    _=P.val (T.val (er u).val):=congrArg P.val (hr u)
    _=T.val (P.val (er u).val):=hPT u
    _=T.val (es (quarticMatchingFiberMap P f r s er es hrow u)).val:=
      congrArg T.val (quarticMatchingFiberMap_original P f r s er es hrow u)
    _=(es (quarticRowPortFlip (quarticMatchingFiberMap P f r s er es hrow u))).val:=
      (hs _).symm

noncomputable def quarticMatchingFiberBitAt (P : Wick.Pairing (id : X→ X)) (f : X→ R)
    (r s : R) (er : QuarticRowPort≃{x : X //f x=r}) (es : QuarticRowPort≃{x : X //f x=s})
    (hrow : ∀u,f (P.val (er u).val)=s) (p : QuarticRowPort) : Fin 2:=
  (((quarticRowPortShift p).trans (quarticMatchingFiberMap P f r s er es hrow)) (1,0)).2

 theorem quarticMatching_fiber_extension (P G T : Wick.Pairing (id : X→ X)) (f : X→ R)
    (r s : R) (er : QuarticRowPort≃{x : X //f x=r}) (es : QuarticRowPort≃{x : X //f x=s})
    (hP : ∀u,f (P.val (er u).val)=s) (hG : ∀u,f (G.val (er u).val)=s)
    (hr : ∀u,(er (quarticRowPortFlip u)).val=T.val (er u).val)
    (hs : ∀u,(es (quarticRowPortFlip u)).val=T.val (es u).val)
    (hPT : ∀u,P.val (T.val (er u).val)=T.val (P.val (er u).val))
    (hGT : ∀u,G.val (T.val (er u).val)=T.val (G.val (er u).val))
    (p : QuarticRowPort) (hseed : P.val (er p).val=G.val (er p).val)
    (hbit : quarticMatchingFiberBitAt P f r s er es hP p=
      quarticMatchingFiberBitAt G f r s er es hG p) :
    ∀u : QuarticRowPort,P.val (er u).val=G.val (er u).val:=by
  let a:=(quarticRowPortShift p).trans (quarticMatchingFiberMap P f r s er es hP)
  let b:=(quarticRowPortShift p).trans (quarticMatchingFiberMap G f r s er es hG)
  have ha : ∀u,a (quarticRowPortFlip u)=quarticRowPortFlip (a u):=by
    intro u
    change quarticMatchingFiberMap P f r s er es hP (quarticRowPortShift p (quarticRowPortFlip u))=_
    rw [quarticRowPortShift_flip]
    exact quarticMatchingFiberMap_commutes P T f r s er es hP hr hs hPT _
  have hb : ∀u,b (quarticRowPortFlip u)=quarticRowPortFlip (b u):=by
    intro u
    change quarticMatchingFiberMap G f r s er es hG (quarticRowPortShift p (quarticRowPortFlip u))=_
    rw [quarticRowPortShift_flip]
    exact quarticMatchingFiberMap_commutes G T f r s er es hG hr hs hGT _
  have h0 : a (0,0)=b (0,0):=by
    apply es.injective
    apply Subtype.ext
    change (es (quarticMatchingFiberMap P f r s er es hP (quarticRowPortShift p (0,0)))).val=
      (es (quarticMatchingFiberMap G f r s er es hG (quarticRowPortShift p (0,0)))).val
    rw [quarticRowPortShift_zero]
    exact (quarticMatchingFiberMap_original P f r s er es hP p).symm.trans
      (hseed.trans (quarticMatchingFiberMap_original G f r s er es hG p))
  have he : a=b:=quarticRowMap_ext_of_seed_bit a b ha hb h0 hbit
  intro u
  have hu:=congrArg (fun e : Equiv.Perm QuarticRowPort=>e ((quarticRowPortShift p).symm u)) he
  change quarticMatchingFiberMap P f r s er es hP (quarticRowPortShift p ((quarticRowPortShift p).symm u))=
    quarticMatchingFiberMap G f r s er es hG (quarticRowPortShift p ((quarticRowPortShift p).symm u)) at hu
  simp only [Equiv.apply_symm_apply] at hu
  exact (quarticMatchingFiberMap_original P f r s er es hP u).trans
    ((congrArg (fun z : QuarticRowPort=>(es z).val) hu).trans
      (quarticMatchingFiberMap_original G f r s er es hG u).symm)

 theorem quarticMatching_partner_fiber_extension
    (P G : Wick.Pairing (id : X→ X)) (f : X→ R) (r s : R)
    (er : QuarticRowPort≃{x : X //f x=r}) (es : QuarticRowPort≃{x : X //f x=s})
    (hP : ∀u,f (P.val (er u).val)=s)
    (hrow : ∀u : QuarticRowPort,P.val (er u).val=G.val (er u).val) :
    ∀u : QuarticRowPort,P.val (es u).val=G.val (es u).val:=by
  intro u
  obtain ⟨v,hv⟩:=(quarticMatchingFiberMap P f r s er es hP).surjective u
  have hx : P.val (er v).val=(es u).val:=by
    rw [quarticMatchingFiberMap_original P f r s er es hP v,hv]
  have hy : G.val (er v).val=(es u).val:=(hrow v).symm.trans hx
  have hpi : P.val (es u).val=(er v).val:=by
    rw [←hx]
    exact P.property.1 _
  have hgi : G.val (es u).val=(er v).val:=by
    rw [←hy]
    exact G.property.1 _
  exact hpi.trans hgi.symm

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `paired_cover_frontier` -/

section

/-! # The literal physical-circle frontier of visited rows

The exploration uses the full original circle matching, including ports
meeting recorded bad rows. An empty frontier means each physical row
component is either entirely visited or entirely unvisited.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber FiniteIncidence
variable {X R : Type*} [Fintype X] [Fintype R]

noncomputable local instance pairedCoverImageQuotientFintype (r : Setoid R) : Fintype (Quotient r):=
  Fintype.ofFinite _

noncomputable def rowCircleFrontier (Q : Wick.Pairing (id : X→ X)) (f : X→ R) (U : Finset R) : Finset X:=
  Finset.univ.filter (fun x=>f x∈U ∧f (Q.val x)∉U)

omit [Fintype R] in
omit [Fintype X] in
noncomputable def visitedRowCircleComponents (Q : Wick.Pairing (id : X→ X)) (f : X→ R)
    (U : Finset R) : Finset (Quotient (imageSetoid Q f)):=
  U.image (Quotient.mk (imageSetoid Q f))

 omit [Fintype R] in
 theorem rowCircleFrontier_empty_membership (Q : Wick.Pairing (id : X→ X)) (f : X→ R)
    (U : Finset R) (hU : rowCircleFrontier Q f U=∅) (x : X) :
    f (Q.val x)∈U ↔ f x∈U:=by
  classical
  have hf (y : X) (hy : f y∈U) : f (Q.val y)∈U:=by
    by_contra hn
    have hm : y∈rowCircleFrontier Q f U:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy,hn⟩
    rw [hU] at hm
    exact Finset.notMem_empty _ hm
  constructor
  · intro h
    simpa only [Q.property.1] using hf (Q.val x) h
  · exact hf x

 omit [Fintype R] in
 theorem rowCircleFrontier_empty_imageSetoid_le (Q : Wick.Pairing (id : X→ X)) (f : X→ R)
    (U : Finset R) (hU : rowCircleFrontier Q f U=∅) :
    imageSetoid Q f≤ Setoid.ker (fun r : R=>r∈U):=by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | edge x=>
    change (f (Q.val x)∈U)=(f x∈U)
    exact propext (rowCircleFrontier_empty_membership Q f U hU x)

 omit [Fintype R] in
 theorem rowCircleFrontier_neighbor_component_visited (Q : Wick.Pairing (id : X→ X)) (f : X→ R)
    (U : Finset R) (x : X) (hx : x∈rowCircleFrontier Q f U) :
    Quotient.mk (imageSetoid Q f) (f (Q.val x))∈visitedRowCircleComponents Q f U:=by
  classical
  have hmem:=(Finset.mem_filter.mp hx).2.1
  refine Finset.mem_image.mpr ⟨f x,hmem,?_⟩
  exact (Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge x))).symm

 omit [Fintype R] in
 theorem rowCircleFrontier_empty_unvisited_component (Q : Wick.Pairing (id : X→ X)) (f : X→ R)
    (U : Finset R) (hU : rowCircleFrontier Q f U=∅) (r : R) (hr : r∉U) :
    Quotient.mk (imageSetoid Q f) r∉visitedRowCircleComponents Q f U:=by
  classical
  intro h
  obtain ⟨s,hs,he⟩:=Finset.mem_image.mp h
  have hh:=rowCircleFrontier_empty_imageSetoid_le Q f U hU (Quotient.exact he)
  change (s∈U)=(r∈U) at hh
  exact hr (hh.mp hs)

 omit [Fintype X] in
 theorem visitedRowCircleComponents_card_le (Q : Wick.Pairing (id : X→ X)) (f : X→ R) (U : Finset R) :
    (visitedRowCircleComponents Q f U).card≤ Nat.card (Quotient (imageSetoid Q f)):=by
  have h:=Finset.card_le_card (Finset.subset_univ (visitedRowCircleComponents Q f U))
  simpa only [Finset.card_univ,←Nat.card_eq_fintype_card] using h

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `paired_cover_state` -/

section

/-! # Genuine paired exploration states with recorded bad-row mates

The data is literal original row/circle/angle incidence. Only good rows
carry four-port charts. The family is a concrete subtype of original
involutions satisfying the stated local transport identities; no reader,
generated-kernel identity, or cardinality bound is part of the data.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
variable {X R : Type*} [Fintype X] [Fintype R]

structure QuarticPairedCoverData (X R : Type*) [Fintype X] [Fintype R] where
  row : X→ R
  circle : Wick.Pairing (id : X→ X)
  angle : Wick.Pairing (id : X→ X)
  badRows : Finset R
  rowChart : ∀r,r∉badRows→ QuarticRowPort≃{x : X //row x=r}
  angle_chart : ∀r (hr : r∉badRows) u,
    (rowChart r hr (quarticRowPortFlip u)).val=angle.val (rowChart r hr u).val
  knownBadMate : {x : X //row x∈badRows}→ X

namespace QuarticPairedCoverData
variable (D : QuarticPairedCoverData X R)

noncomputable def targetRow (P : Wick.Pairing (id : X→ X)) (r : R) (hr : r∉D.badRows) : R:=
  D.row (P.val (D.rowChart r hr (0,0)).val)

structure Valid (P : Wick.Pairing (id : X→ X)) : Prop where
  bad_mates : ∀x (hx : D.row x∈D.badRows),P.val x=D.knownBadMate ⟨x,hx⟩
  whole_row : ∀r (hr : r∉D.badRows) u,D.row (P.val (D.rowChart r hr u).val)=D.targetRow P r hr
  target_good : ∀r (hr : r∉D.badRows),D.targetRow P r hr∉D.badRows
  target_ne : ∀r (hr : r∉D.badRows),D.targetRow P r hr≠r
  angle_commute : ∀x,D.row x∉D.badRows→ P.val (D.angle.val x)=D.angle.val (P.val x)
  circle_commute : ∀x,D.row x∉D.badRows→ P.val (D.circle.val x)=D.circle.val (P.val x)

abbrev Pairing:={P : Wick.Pairing (id : X→ X) //D.Valid P}

def MateClosed (P : Wick.Pairing (id : X→ X)) (U : Finset R) : Prop:=
  ∀x,D.row x∈U→ D.row (P.val x)∈U

 theorem mateClosed_membership_iff (P : Wick.Pairing (id : X→ X)) (U : Finset R)
    (hU : D.MateClosed P U) (x : X) : D.row (P.val x)∈U ↔ D.row x∈U:=by
  constructor
  · intro h
    simpa only [P.property.1] using hU (P.val x) h
  · exact hU x

 theorem whole_row_at (P : D.Pairing) (r : R) (hr : r∉D.badRows) (x : X) (hx : D.row x=r) :
    D.row (P.val.val x)=D.targetRow P.val r hr:=by
  let u:=(D.rowChart r hr).symm ⟨x,hx⟩
  have hu : (D.rowChart r hr u).val=x:=
    congrArg Subtype.val ((D.rowChart r hr).apply_symm_apply ⟨x,hx⟩)
  rw [←hu]
  exact P.property.whole_row r hr u

 theorem target_row_back (P : D.Pairing) (r : R) (hr : r∉D.badRows) (x : X)
    (hx : D.row x=D.targetRow P.val r hr) : D.row (P.val.val x)=r:=by
  let s:=D.targetRow P.val r hr
  have hs : s∉D.badRows:=P.property.target_good r hr
  let F:=quarticMatchingFiberMap P.val D.row r s (D.rowChart r hr) (D.rowChart s hs)
    (P.property.whole_row r hr)
  let u:=(D.rowChart s hs).symm ⟨x,hx⟩
  obtain ⟨v,hv⟩:=F.surjective u
  have hu : (D.rowChart s hs u).val=x:=
    congrArg Subtype.val ((D.rowChart s hs).apply_symm_apply ⟨x,hx⟩)
  have hp : P.val.val (D.rowChart r hr v).val=x:=by
    calc
      _=(D.rowChart s hs (F v)).val:=quarticMatchingFiberMap_original P.val D.row r s
        (D.rowChart r hr) (D.rowChart s hs) (P.property.whole_row r hr) v
      _=x:=by rw [hv];exact hu
  have hback : P.val.val x=(D.rowChart r hr v).val:=by
    rw [←hp]
    exact P.val.property.1 _
  rw [hback]
  exact (D.rowChart r hr v).property

 theorem good_mate_good (P : D.Pairing) (x : X) (hx : D.row x∉D.badRows) :
    D.row (P.val.val x)∉D.badRows:=by
  rw [D.whole_row_at P (D.row x) hx x rfl]
  exact P.property.target_good _ hx

 theorem badRows_mateClosed (P : D.Pairing) : D.MateClosed P.val D.badRows:=by
  intro x hx
  by_contra hn
  have h:=D.good_mate_good P (P.val.val x) hn
  rw [P.val.property.1] at h
  exact h hx

 theorem fresh_mate_row_not_visited (P : D.Pairing) (U : Finset R)
    (hU : D.MateClosed P.val U) (x : X) (hx : D.row x∉U) : D.row (P.val.val x)∉U:=by
  intro h
  exact hx ((D.mateClosed_membership_iff P.val U hU x).mp h)

 theorem fresh_mate_row_ne (P : D.Pairing) (U : Finset R) (hB : D.badRows⊆U)
    (x : X) (hx : D.row x∉U) : D.row (P.val.val x)≠D.row x:=by
  have hr : D.row x∉D.badRows:=fun h=>hx (hB h)
  rw [D.whole_row_at P (D.row x) hr x rfl]
  exact P.property.target_ne _ hr

noncomputable def extendRows (P : D.Pairing) (U : Finset R) (x : X) : Finset R:=
  insert (D.row x) (insert (D.row (P.val.val x)) U)

 theorem extendRows_card (P : D.Pairing) (U : Finset R) (hB : D.badRows⊆U)
    (hU : D.MateClosed P.val U) (x : X) (hx : D.row x∉U) :
    (D.extendRows P U x).card=U.card+2:=by
  classical
  have hm:=D.fresh_mate_row_not_visited P U hU x hx
  have hn:=D.fresh_mate_row_ne P U hB x hx
  have ho : D.row x∉insert (D.row (P.val.val x)) U:=by
    simp only [Finset.mem_insert,not_or]
    exact ⟨hn.symm,hx⟩
  rw [extendRows,Finset.card_insert_of_notMem ho,Finset.card_insert_of_notMem hm]

 theorem extendRows_mateClosed (P : D.Pairing) (U : Finset R) (hB : D.badRows⊆U)
    (hU : D.MateClosed P.val U) (x : X) (hx : D.row x∉U) :
    D.MateClosed P.val (D.extendRows P U x):=by
  classical
  have hr : D.row x∉D.badRows:=fun h=>hx (hB h)
  have hm:=D.fresh_mate_row_not_visited P U hU x hx
  have hs : D.row (P.val.val x)∉D.badRows:=fun h=>hm (hB h)
  have htarget : D.row (P.val.val x)=D.targetRow P.val (D.row x) hr:=D.whole_row_at P _ hr x rfl
  intro y hy
  simp only [extendRows,Finset.mem_insert] at hy ⊢
  rcases hy with hy|hy|hy
  · exact Or.inr (Or.inl ((D.whole_row_at P _ hr y hy).trans htarget.symm))
  · exact Or.inl (D.target_row_back P _ hr y (hy.trans htarget))
  · exact Or.inr (Or.inr (hU y hy))

 theorem frontier_entering_mate (P : D.Pairing) (U : Finset R) (hB : D.badRows⊆U)
    (x : X) (hx : x∈rowCircleFrontier D.circle D.row U) :
    P.val.val (D.circle.val x)=D.circle.val (P.val.val x):=by
  have hy : D.row (D.circle.val x)∉U:=(Finset.mem_filter.mp hx).2.2
  have hg : D.row (D.circle.val x)∉D.badRows:=fun h=>hy (hB h)
  have hc:=P.property.circle_commute (D.circle.val x) hg
  rw [D.circle.property.1] at hc
  have h:=congrArg D.circle.val hc
  simpa only [D.circle.property.1] using h.symm

end QuarticPairedCoverData
end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `paired_cover_entering_slot` -/

section

/-! # The computed entering slot of paired exploration

The next input port depends only on the known visited rows and physical
circle matching. It uses a new seed exactly when that full physical
frontier is empty. Otherwise the entering mate is forced by known mates.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
variable {X R : Type*} [Fintype X] [Fintype R]
namespace QuarticPairedCoverData
variable (D : QuarticPairedCoverData X R)

 theorem exists_unvisited_row (U : Finset R) (hU : U≠Finset.univ) : ∃r : R,r∉U:=by
  classical
  by_contra hn
  apply hU
  apply Finset.eq_univ_of_forall
  intro r
  by_contra hr
  exact hn ⟨r,hr⟩

noncomputable def firstUnvisitedRow (U : Finset R) (hU : U≠Finset.univ) : R:=
  Classical.choose (exists_unvisited_row U hU)

 theorem firstUnvisitedRow_not_mem (U : Finset R) (hU : U≠Finset.univ) :
    firstUnvisitedRow U hU∉U:=Classical.choose_spec (exists_unvisited_row U hU)

noncomputable def enteringSlot (U : Finset R) (hB : D.badRows⊆U) (hU : U≠Finset.univ) : X:=
  if hf : (rowCircleFrontier D.circle D.row U).Nonempty then
    D.circle.val (Classical.choose hf)
  else
    (D.rowChart (firstUnvisitedRow U hU)
      (fun h=>(firstUnvisitedRow_not_mem U hU) (hB h)) (0,0)).val

 theorem enteringSlot_not_visited (U : Finset R) (hB : D.badRows⊆U) (hU : U≠Finset.univ) :
    D.row (D.enteringSlot U hB hU)∉U:=by
  classical
  by_cases hf : (rowCircleFrontier D.circle D.row U).Nonempty
  · rw [enteringSlot,dite_eq_left hf]
    exact (Finset.mem_filter.mp (Classical.choose_spec hf)).2.2
  · rw [enteringSlot,dite_eq_right hf]
    rw [(D.rowChart _ _ (0,0)).property]
    exact firstUnvisitedRow_not_mem U hU

 theorem enteringSlot_from_frontier (U : Finset R) (hB : D.badRows⊆U) (hU : U≠Finset.univ)
    (hf : (rowCircleFrontier D.circle D.row U).Nonempty) :
    ∃x : X,x∈rowCircleFrontier D.circle D.row U ∧D.enteringSlot U hB hU=D.circle.val x:=by
  refine ⟨Classical.choose hf,Classical.choose_spec hf,?_⟩
  rw [enteringSlot,dite_eq_left hf]

 theorem entering_mate_eq_of_frontier (P G : D.Pairing) (U : Finset R)
    (hB : D.badRows⊆U) (hU : U≠Finset.univ)
    (hknown : ∀x,D.row x∈U→ P.val.val x=G.val.val x)
    (hf : (rowCircleFrontier D.circle D.row U).Nonempty) :
    P.val.val (D.enteringSlot U hB hU)=G.val.val (D.enteringSlot U hB hU):=by
  obtain ⟨x,hx,he⟩:=D.enteringSlot_from_frontier U hB hU hf
  have hp:=D.frontier_entering_mate P U hB x hx
  have hg:=D.frontier_entering_mate G U hB x hx
  rw [he]
  exact hp.trans ((congrArg D.circle.val (hknown x (Finset.mem_filter.mp hx).2.1)).trans hg.symm)

 theorem entering_new_component_of_no_frontier (U : Finset R) (hB : D.badRows⊆U)
    (hU : U≠Finset.univ) (hf : rowCircleFrontier D.circle D.row U=∅) :
    Quotient.mk (MatchingFiber.imageSetoid D.circle D.row) (D.row (D.enteringSlot U hB hU))∉
      visitedRowCircleComponents D.circle D.row U:=
  rowCircleFrontier_empty_unvisited_component D.circle D.row U hf _
    (D.enteringSlot_not_visited U hB hU)

end QuarticPairedCoverData
end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `paired_cover_port_label` -/

section

/-! # A computed original port label for every good physical row

Bad-row labels are ignored. Good labels are the literal inverses of the
provided physical four-slot charts. This makes the exploration bit a
function of the original mate value, with no dependent target-row code.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
variable {X R : Type*} [Fintype X] [Fintype R]
namespace QuarticPairedCoverData
variable (D : QuarticPairedCoverData X R)

 theorem rowChart_symm_transport (r s : R) (hr : r∉D.badRows) (hs : s∉D.badRows)
    (x : X) (hx : D.row x=r) (hy : D.row x=s) (hrs : r=s) :
    (D.rowChart r hr).symm ⟨x,hx⟩=(D.rowChart s hs).symm ⟨x,hy⟩:=by
  cases hrs
  rfl

noncomputable def originalSlotPort (x : X) : QuarticRowPort:=
  if hx : D.row x∉D.badRows then (D.rowChart (D.row x) hx).symm ⟨x,rfl⟩ else (0,0)

 theorem originalSlotPort_rowChart (r : R) (hr : r∉D.badRows) (u : QuarticRowPort) :
    D.originalSlotPort (D.rowChart r hr u).val=u:=by
  classical
  let x:=(D.rowChart r hr u).val
  have hx : D.row x=r:=(D.rowChart r hr u).property
  have hg : D.row x∉D.badRows:=by rw [hx];exact hr
  change D.originalSlotPort x=u
  rw [originalSlotPort,dite_eq_left hg]
  calc
    _=(D.rowChart r hr).symm ⟨x,hx⟩:=D.rowChart_symm_transport _ r hg hr x rfl hx hx
    _=u:=by change (D.rowChart r hr).symm (D.rowChart r hr u)=u;exact (D.rowChart r hr).symm_apply_apply u

 theorem rowChart_originalSlotPort (r : R) (hr : r∉D.badRows) (x : X) (hx : D.row x=r) :
    (D.rowChart r hr (D.originalSlotPort x)).val=x:=by
  let u:=(D.rowChart r hr).symm ⟨x,hx⟩
  have hu : (D.rowChart r hr u).val=x:=
    congrArg Subtype.val ((D.rowChart r hr).apply_symm_apply ⟨x,hx⟩)
  have hp : D.originalSlotPort x=u:=by
    rw [←hu,D.originalSlotPort_rowChart r hr u]
  rw [hp]
  exact hu

 theorem originalSlotPort_mate_fiberMap (P : Wick.Pairing (id : X→ X))
    (r s : R) (hr : r∉D.badRows) (hs : s∉D.badRows)
    (hrow : ∀u,D.row (P.val (D.rowChart r hr u).val)=s) (u : QuarticRowPort) :
    D.originalSlotPort (P.val (D.rowChart r hr u).val)=
      quarticMatchingFiberMap P D.row r s (D.rowChart r hr) (D.rowChart s hs) hrow u:=by
  rw [quarticMatchingFiberMap_original P D.row r s (D.rowChart r hr) (D.rowChart s hs) hrow u]
  exact D.originalSlotPort_rowChart s hs _

 theorem quarticMatchingFiberBitAt_eq_original (P : Wick.Pairing (id : X→ X))
    (r s : R) (hr : r∉D.badRows) (hs : s∉D.badRows)
    (hrow : ∀u,D.row (P.val (D.rowChart r hr u).val)=s) (p : QuarticRowPort) :
    quarticMatchingFiberBitAt P D.row r s (D.rowChart r hr) (D.rowChart s hs) hrow p=
      (D.originalSlotPort (P.val (D.rowChart r hr (quarticRowPortShift p (1,0))).val)).2:=by
  change (quarticMatchingFiberMap P D.row r s (D.rowChart r hr) (D.rowChart s hs) hrow
    (quarticRowPortShift p (1,0))).2=_
  exact (congrArg Prod.snd (D.originalSlotPort_mate_fiberMap P r s hr hs hrow _)).symm

end QuarticPairedCoverData
end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `paired_cover_step_recovery` -/

section

/-! # One recorded bit recovers both newly visited physical rows

The entered original mate fixes the target row. One actual port bit fixes
the complete row bijection, and involution gives its inverse. Thus both
rows are marked visited together with no second orientation record.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
variable {X R : Type*} [Fintype X] [Fintype R]
namespace QuarticPairedCoverData
variable (D : QuarticPairedCoverData X R)

noncomputable def enteringBit (P : D.Pairing) (U : Finset R) (hB : D.badRows⊆U)
    (hU : U≠Finset.univ) : Fin 2:=
  let x:=D.enteringSlot U hB hU
  let hr : D.row x∉D.badRows:=fun h=>(D.enteringSlot_not_visited U hB hU) (hB h)
  (D.originalSlotPort (P.val.val (D.rowChart (D.row x) hr
    (quarticRowPortShift (D.originalSlotPort x) (1,0))).val)).2

 theorem entered_rows_eq (P G : D.Pairing) (U : Finset R) (hB : D.badRows⊆U)
    (hU : U≠Finset.univ)
    (hseed : P.val.val (D.enteringSlot U hB hU)=G.val.val (D.enteringSlot U hB hU)) :
    D.extendRows P U (D.enteringSlot U hB hU)=D.extendRows G U (D.enteringSlot U hB hU):=by
  unfold extendRows
  rw [hseed]

 theorem entered_pair_mates_recovered (P G : D.Pairing) (U : Finset R)
    (hB : D.badRows⊆U) (hU : U≠Finset.univ)
    (hknown : ∀z,D.row z∈U→ P.val.val z=G.val.val z)
    (hseed : P.val.val (D.enteringSlot U hB hU)=G.val.val (D.enteringSlot U hB hU))
    (hbit : D.enteringBit P U hB hU=D.enteringBit G U hB hU) :
    ∀z,D.row z∈D.extendRows P U (D.enteringSlot U hB hU)→ P.val.val z=G.val.val z:=by
  let x:=D.enteringSlot U hB hU
  let r:=D.row x
  have hr : r∉D.badRows:=fun h=>(D.enteringSlot_not_visited U hB hU) (hB h)
  let p:=D.originalSlotPort x
  let er:=D.rowChart r hr
  have hentry : (er p).val=x:=D.rowChart_originalSlotPort r hr x rfl
  let s:=D.row (P.val.val x)
  have hs : s∉D.badRows:=D.good_mate_good P x hr
  let es:=D.rowChart s hs
  have hrowP : ∀u,D.row (P.val.val (er u).val)=s:=by
    intro u
    exact (D.whole_row_at P r hr (er u).val (er u).property).trans
      (D.whole_row_at P r hr x rfl).symm
  have hrowG : ∀u,D.row (G.val.val (er u).val)=s:=by
    intro u
    exact (D.whole_row_at G r hr (er u).val (er u).property).trans
      ((D.whole_row_at G r hr x rfl).symm.trans (congrArg D.row hseed.symm))
  have hPT : ∀u,P.val.val (D.angle.val (er u).val)=D.angle.val (P.val.val (er u).val):=by
    intro u
    exact P.property.angle_commute _ (by rw [(er u).property];exact hr)
  have hGT : ∀u,G.val.val (D.angle.val (er u).val)=D.angle.val (G.val.val (er u).val):=by
    intro u
    exact G.property.angle_commute _ (by rw [(er u).property];exact hr)
  have hseed0 : P.val.val (er p).val=G.val.val (er p).val:=by
    rw [hentry]
    exact hseed
  have hbit0 : quarticMatchingFiberBitAt P.val D.row r s er es hrowP p=
      quarticMatchingFiberBitAt G.val D.row r s er es hrowG p:=by
    calc
      _=D.enteringBit P U hB hU:=D.quarticMatchingFiberBitAt_eq_original P.val r s hr hs hrowP p
      _=D.enteringBit G U hB hU:=hbit
      _=_:=(D.quarticMatchingFiberBitAt_eq_original G.val r s hr hs hrowG p).symm
  have hsource : ∀u,P.val.val (er u).val=G.val.val (er u).val:=
    quarticMatching_fiber_extension P.val G.val D.angle D.row r s er es hrowP hrowG
      (D.angle_chart r hr) (D.angle_chart s hs) hPT hGT p hseed0 hbit0
  have hpartner : ∀u,P.val.val (es u).val=G.val.val (es u).val:=
    quarticMatching_partner_fiber_extension P.val G.val D.row r s er es hrowP hsource
  intro z hz
  simp only [extendRows,Finset.mem_insert] at hz
  rcases hz with hz|hz|hz
  · let u:=er.symm ⟨z,hz⟩
    have hu : (er u).val=z:=congrArg Subtype.val (er.apply_symm_apply ⟨z,hz⟩)
    rw [←hu]
    exact hsource u
  · let u:=es.symm ⟨z,hz⟩
    have hu : (es u).val=z:=congrArg Subtype.val (es.apply_symm_apply ⟨z,hz⟩)
    rw [←hu]
    exact hpartner u
  · exact hknown z hz

end QuarticPairedCoverData
end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `paired_cover_code` -/

section

/-! # A literal paired incidence exploration code

Each step appends one bit for a whole fresh row pair. An original mate is
recorded only when the full physical-circle frontier is empty. The writer
never records a seed/nonseed flag: that choice is computed from the visited
physical rows. Fuel is finite and does not contain a desired output word.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges

structure PairedCoverCode (X : Type*) where
  seeds : List X
  bits : List (Fin 2)

namespace PairedCoverCode
variable {X : Type*}
def empty : PairedCoverCode X:=⟨[],[]⟩

@[ext] theorem ext {A B : PairedCoverCode X} (hs : A.seeds=B.seeds) (hb : A.bits=B.bits) : A=B:=by
  cases A
  cases B
  cases hs
  cases hb
  rfl
end PairedCoverCode

variable {X R : Type*} [Fintype X] [Fintype R]
namespace QuarticPairedCoverData
variable (D : QuarticPairedCoverData X R)

noncomputable def exploreCode : ℕ→ D.Pairing→ Finset R→ PairedCoverCode X
  | 0,_,_=>PairedCoverCode.empty
  | n+1,P,U=>
      if hB : D.badRows⊆U then
        if hU : U=Finset.univ then PairedCoverCode.empty else
          let x:=D.enteringSlot U hB hU
          let V:=D.extendRows P U x
          let tail:=exploreCode n P V
          { seeds:=if rowCircleFrontier D.circle D.row U=∅ then P.val.val x::tail.seeds else tail.seeds
            bits:=D.enteringBit P U hB hU::tail.bits }
      else PairedCoverCode.empty

 theorem exploreCode_zero (P : D.Pairing) (U : Finset R) : D.exploreCode 0 P U=PairedCoverCode.empty:=rfl

 theorem exploreCode_succ_full (n : ℕ) (P : D.Pairing) :
    D.exploreCode (n+1) P Finset.univ=PairedCoverCode.empty:=by
  rw [exploreCode,dite_eq_left (Finset.subset_univ _),dite_eq_left rfl]

 theorem exploreCode_succ_step (n : ℕ) (P : D.Pairing) (U : Finset R)
    (hB : D.badRows⊆U) (hU : U≠Finset.univ) :
    D.exploreCode (n+1) P U=
      { seeds:=if rowCircleFrontier D.circle D.row U=∅ then
          P.val.val (D.enteringSlot U hB hU)::
            (D.exploreCode n P (D.extendRows P U (D.enteringSlot U hB hU))).seeds
        else (D.exploreCode n P (D.extendRows P U (D.enteringSlot U hB hU))).seeds
        bits:=D.enteringBit P U hB hU::
          (D.exploreCode n P (D.extendRows P U (D.enteringSlot U hB hU))).bits }:=by
  rw [exploreCode,dite_eq_left hB,dite_eq_right hU]

noncomputable def pairedCoverCode (P : D.Pairing) : PairedCoverCode X:=
  D.exploreCode (Fintype.card R) P D.badRows

end QuarticPairedCoverData
end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `paired_cover_code_injective` -/

section

/-! # The computed paired exploration recovers the original involution

The induction compares actual original mates, never an assumed reader.
A frontier forces the entering mate; a new component reads its recorded
seed. One bit recovers both fresh rows, so the known domain grows by two.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
variable {X R : Type*} [Fintype X] [Fintype R]
namespace QuarticPairedCoverData
variable (D : QuarticPairedCoverData X R)

 theorem exploreCode_mates_of_eq (n : ℕ) (P G : D.Pairing) (U : Finset R)
    (hB : D.badRows⊆U) (hUP : D.MateClosed P.val U) (hUG : D.MateClosed G.val U)
    (hsize : (Finset.univ\U).card≤ n)
    (hknown : ∀x,D.row x∈U→ P.val.val x=G.val.val x)
    (hcode : D.exploreCode n P U=D.exploreCode n G U) :
    ∀x,P.val.val x=G.val.val x:=by
  classical
  induction n generalizing P G U with
  | zero=>
    have hfull : U=Finset.univ:=by
      apply Finset.eq_univ_of_forall
      intro r
      by_contra hr
      have hm : r∈Finset.univ\U:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hr⟩
      have hp:=Finset.card_pos.mpr ⟨r,hm⟩
      omega
    intro x
    exact hknown x (by rw [hfull];exact Finset.mem_univ _)
  | succ n ih=>
    by_cases hU : U=Finset.univ
    · intro x
      exact hknown x (by rw [hU];exact Finset.mem_univ _)
    · let x:=D.enteringSlot U hB hU
      let VP:=D.extendRows P U x
      let VG:=D.extendRows G U x
      have hp:=D.exploreCode_succ_step n P U hB hU
      have hg:=D.exploreCode_succ_step n G U hB hU
      have hc:=hp.symm.trans (hcode.trans hg)
      have hbits : D.enteringBit P U hB hU::(D.exploreCode n P VP).bits=
          D.enteringBit G U hB hU::(D.exploreCode n G VG).bits:=
        congrArg PairedCoverCode.bits hc
      obtain ⟨hbit,hbitTail⟩:=List.cons.inj hbits
      have hseeds : (if rowCircleFrontier D.circle D.row U=∅ then
          P.val.val x::(D.exploreCode n P VP).seeds else (D.exploreCode n P VP).seeds)=
        (if rowCircleFrontier D.circle D.row U=∅ then
          G.val.val x::(D.exploreCode n G VG).seeds else (D.exploreCode n G VG).seeds):=
        congrArg PairedCoverCode.seeds hc
      have hseedTail : P.val.val x=G.val.val x ∧
          (D.exploreCode n P VP).seeds=(D.exploreCode n G VG).seeds:=by
        by_cases hf : rowCircleFrontier D.circle D.row U=∅
        · simp only [ite_eq_left hf] at hseeds
          exact List.cons.inj hseeds
        · simp only [ite_eq_right hf] at hseeds
          exact ⟨D.entering_mate_eq_of_frontier P G U hB hU hknown
            (Finset.nonempty_iff_ne_empty.mpr hf),hseeds⟩
      have hrows : VP=VG:=D.entered_rows_eq P G U hB hU hseedTail.1
      have htail : D.exploreCode n P VP=D.exploreCode n G VG:=PairedCoverCode.ext hseedTail.2 hbitTail
      have htail' : D.exploreCode n P VP=D.exploreCode n G VP:=
        htail.trans (congrArg (fun V : Finset R=>D.exploreCode n G V) hrows.symm)
      have hnew : D.row x∉U:=D.enteringSlot_not_visited U hB hU
      have hcard : VP.card=U.card+2:=D.extendRows_card P U hB hUP x hnew
      have hBP : D.badRows⊆VP:=by
        intro r hr
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hB hr))
      have hVP : D.MateClosed P.val VP:=D.extendRows_mateClosed P U hB hUP x hnew
      have hVG : D.MateClosed G.val VP:=by
        rw [hrows]
        exact D.extendRows_mateClosed G U hB hUG x hnew
      have hpartU:=(Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U))
      have hpartV:=(Finset.card_sdiff_add_card_eq_card (Finset.subset_univ VP))
      have hsizeV : (Finset.univ\VP).card≤ n:=by
        simp only [Finset.card_univ] at hpartU hpartV
        omega
      have hknownV : ∀z,D.row z∈VP→ P.val.val z=G.val.val z:=
        D.entered_pair_mates_recovered P G U hB hU hknown hseedTail.1 hbit
      exact ih P G VP hBP hVP hVG hsizeV hknownV htail'

 theorem pairedCoverCode_injective : Function.Injective D.pairedCoverCode:=by
  classical
  intro P G hcode
  apply Subtype.ext
  apply Wick.Pairing.ext
  have hsize : (Finset.univ\D.badRows).card≤ Fintype.card R:=by
    have h:=Finset.card_le_card (Finset.sdiff_subset : Finset.univ\D.badRows⊆Finset.univ)
    simpa only [Finset.card_univ] using h
  have hknown : ∀x,D.row x∈D.badRows→ P.val.val x=G.val.val x:=by
    intro x hx
    exact (P.property.bad_mates x hx).trans (G.property.bad_mates x hx).symm
  exact D.exploreCode_mates_of_eq (Fintype.card R) P G D.badRows (Finset.Subset.refl _)
    (D.badRows_mateClosed P) (D.badRows_mateClosed G) hsize hknown hcode

end QuarticPairedCoverData
end EllipsoidFitting.Graph.MatchingEdges

end
