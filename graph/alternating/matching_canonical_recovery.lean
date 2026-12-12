import graph.two.slot_circle_cycle_recovery
import graph.alternating.matching_slot_frontier
import graph.quartic.paired_cover_code_injective

/-!
# Matching canonical recovery

This module collects the following parts, each in its own section:

- `circle_cycle_extension`: Entered circle-cycle recovery in the unchanged original slot space
- `matching_canonical_recovery`: A terminating canonical alternating decoder on original slots
-/

/-! ## `circle_cycle_extension` -/

section

/-! # Entered circle-cycle recovery in the unchanged original slot space

The endpoint chart is selected from the actual physical matching Q and
shifted so the supplied original entering slot is its zero port. The
record retains original slots. Equality of records recovers every mate
in the genuine P/Q component, including its complete original domain.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots
open MatchingFiber FiniteIncidence
variable {X : Type*} [Fintype X]
noncomputable local instance (Q : Wick.Pairing (id : X→ X)) : Fintype (Edge Q):=Fintype.ofFinite _

omit [Fintype X] in
noncomputable def enteredCircleChart (Q : Wick.Pairing (id : X→ X)) (x : X) : Edge Q×Fin 2≃X:=
  (Equiv.prodCongr (Equiv.refl (Edge Q))
    (Equiv.swap (0 : Fin 2) (((endpointsEquiv Q).symm x).2))).trans (endpointsEquiv Q)

 omit [Fintype X] in
 theorem enteredCircleChart_zero (Q : Wick.Pairing (id : X→ X)) (x : X) :
    enteredCircleChart Q x (edgeOf Q x,0)=x:=by
  change endpointsEquiv Q (edgeOf Q x,Equiv.swap 0 (((endpointsEquiv Q).symm x).2) 0)=x
  rw [Equiv.swap_apply_left]
  exact (endpointsEquiv Q).apply_symm_apply x

 omit [Fintype X] in
 theorem enteredCircleChart_edge (Q : Wick.Pairing (id : X→ X)) (x : X) (a : Edge Q×Fin 2) :
    edgeOf Q (enteredCircleChart Q x a)=a.1:=by
  exact edgeOf_endpoint Q _ _

 omit [Fintype X] in
 theorem enteredCircleChart_symm_edge (Q : Wick.Pairing (id : X→ X)) (x z : X) :
    ((enteredCircleChart Q x).symm z).1=edgeOf Q z:=by
  have h:=enteredCircleChart_edge Q x ((enteredCircleChart Q x).symm z)
  simpa only [Equiv.apply_symm_apply] using h.symm

omit [Fintype X] in
noncomputable def circlePairingInChart (P Q : Wick.Pairing (id : X→ X)) (x : X) : TwoSlotCycle.Pairing (Edge Q):=by
  let e:=enteredCircleChart Q x
  refine ⟨e.trans (P.val.trans e.symm),?_,?_⟩
  · intro z
    change e.symm (P.val (e (e.symm (P.val (e z)))))=z
    rw [Equiv.apply_symm_apply,P.property.1,Equiv.symm_apply_apply]
  · intro z hz
    have hh:=congrArg e hz
    change e (e.symm (P.val (e z)))=e z at hh
    rw [Equiv.apply_symm_apply] at hh
    exact P.property.2 (e z) hh

 omit [Fintype X] in
 theorem circlePairingInChart_apply (P Q : Wick.Pairing (id : X→ X)) (x : X) (z : Edge Q×Fin 2) :
    (circlePairingInChart P Q x).val z=
      (enteredCircleChart Q x).symm (P.val (enteredCircleChart Q x z)):=rfl

 omit [Fintype X] in
 theorem circlePairingInChart_setoid (P Q : Wick.Pairing (id : X→ X)) (x : X) :
    TwoSlotCycle.circleSetoid (circlePairingInChart P Q x)=imageSetoid P (edgeOf Q):=by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge z=>
      have hh : (imageSetoid P (edgeOf Q)).r (edgeOf Q (P.val (enteredCircleChart Q x z)))
          (edgeOf Q (enteredCircleChart Q x z)):=
        Relation.EqvGen.rel _ _ (EdgeStep.edge (enteredCircleChart Q x z))
      change (imageSetoid P (edgeOf Q)).r
        ((circlePairingInChart P Q x).val z).1 z.1
      rw [circlePairingInChart_apply,enteredCircleChart_symm_edge]
      simpa only [enteredCircleChart_edge] using hh
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge z=>
      have hh : (TwoSlotCycle.circleSetoid (circlePairingInChart P Q x)).r
          ((circlePairingInChart P Q x).val ((enteredCircleChart Q x).symm z)).1
          (((enteredCircleChart Q x).symm z).1):=
        Relation.EqvGen.rel _ _ (EdgeStep.edge ((enteredCircleChart Q x).symm z))
      change (TwoSlotCycle.circleSetoid (circlePairingInChart P Q x)).r (edgeOf Q (P.val z)) (edgeOf Q z)
      change (TwoSlotCycle.circleSetoid (circlePairingInChart P Q x)).r
        ((circlePairingInChart P Q x).val ((enteredCircleChart Q x).symm z)).1
        (((enteredCircleChart Q x).symm z).1) at hh
      simpa only [circlePairingInChart_apply,Equiv.apply_symm_apply,enteredCircleChart_symm_edge] using hh

noncomputable def originalCircleTargets (n : ℕ) (P Q : Wick.Pairing (id : X→ X)) (x : X) : List X:=
  (TwoSlotCycle.enteredTargets n (circlePairingInChart P Q x) (edgeOf Q x)).map (enteredCircleChart Q x)

 omit [Fintype X] in
 theorem originalCircleTargets_length (n : ℕ) (P Q : Wick.Pairing (id : X→ X)) (x : X) :
    (originalCircleTargets n P Q x).length=n:=by
  rw [originalCircleTargets,List.length_map,TwoSlotCycle.enteredTargets_length]

 theorem original_circle_record_ext (n : ℕ) (P G Q : Wick.Pairing (id : X→ X)) (x : X)
    (hP : (quotientPhysicalSupport (imageSetoid P (edgeOf Q)) (Quotient.mk _ (edgeOf Q x))).card=n+2)
    (hG : (quotientPhysicalSupport (imageSetoid G (edgeOf Q)) (Quotient.mk _ (edgeOf Q x))).card=n+2)
    (hentry : P.val x=G.val x)
    (hcode : originalCircleTargets n P Q x=originalCircleTargets n G Q x)
    (z : X) (hz : (pairSetoid P Q).r z x) : P.val z=G.val z:=by
  let e:=enteredCircleChart Q x
  have hPc : (quotientPhysicalSupport (TwoSlotCycle.circleSetoid (circlePairingInChart P Q x))
      (Quotient.mk _ (edgeOf Q x))).card=n+2:=by
    rw [circlePairingInChart_setoid]
    exact hP
  have hGc : (quotientPhysicalSupport (TwoSlotCycle.circleSetoid (circlePairingInChart G Q x))
      (Quotient.mk _ (edgeOf Q x))).card=n+2:=by
    rw [circlePairingInChart_setoid]
    exact hG
  have he : (circlePairingInChart P Q x).val (edgeOf Q x,0)=
      (circlePairingInChart G Q x).val (edgeOf Q x,0):=by
    rw [circlePairingInChart_apply,circlePairingInChart_apply,enteredCircleChart_zero,hentry]
  have hc : TwoSlotCycle.enteredTargets n (circlePairingInChart P Q x) (edgeOf Q x)=
      TwoSlotCycle.enteredTargets n (circlePairingInChart G Q x) (edgeOf Q x):=by
    have hh:=congrArg (fun L : List X=>L.map e.symm) hcode
    simpa only [e,originalCircleTargets,List.map_map,Function.comp_def,Equiv.symm_apply_apply,List.map_id_fun',id_eq] using hh
  have hf (a b : X) : edgeOf Q a=edgeOf Q b ↔ (matchingSetoid Q).r a b:=Quotient.eq
  have hr:=Quotient.exact (pairSetoid_le_image P Q (edgeOf Q) hf hz)
  have hz' : (TwoSlotCycle.circleSetoid (circlePairingInChart P Q x)).r (e.symm z).1 (edgeOf Q x):=by
    rw [circlePairingInChart_setoid]
    simpa only [e,enteredCircleChart_symm_edge] using hr
  have hh:=TwoSlotCycle.entered_circle_record_ext n (circlePairingInChart P Q x)
    (circlePairingInChart G Q x) (edgeOf Q x) hPc hGc he hc (e.symm z) hz'
  have heq:=congrArg e hh
  simpa only [e,circlePairingInChart_apply,Equiv.apply_symm_apply] using heq


/-- Local original-mate recovery identifies the entire unchanged component domain. -/
 theorem original_component_domain_eq (P G Q : Wick.Pairing (id : X→ X)) (x : X)
    (h : ∀z,(pairSetoid P Q).r z x→ P.val z=G.val z) :
    circleClassSlots P Q x=circleClassSlots G Q x:=by
  let F : X→ Prop:=fun z=>(pairSetoid P Q).r z x
  have hPz (z : X) : F (P.val z) ↔ F z:=by
    have hh : (pairSetoid P Q).r (P.val z) z:=(le_sup_left : matchingSetoid P≤ pairSetoid P Q) (Or.inr rfl)
    exact ⟨fun hz=>(pairSetoid P Q).trans ((pairSetoid P Q).symm hh) hz,
      fun hz=>(pairSetoid P Q).trans hh hz⟩
  have hGz (z : X) : F (G.val z) ↔ F z:=by
    constructor
    · intro hz
      have he : P.val (G.val z)=z:=(h (G.val z) hz).trans (G.property.1 z)
      exact he ▸ ((hPz (G.val z)).mpr hz)
    · intro hz
      rw [←h z hz]
      exact (hPz z).mpr hz
  have hQz (z : X) : F (Q.val z) ↔ F z:=by
    have hh : (pairSetoid P Q).r (Q.val z) z:=(le_sup_right : matchingSetoid Q≤ pairSetoid P Q) (Or.inr rfl)
    exact ⟨fun hz=>(pairSetoid P Q).trans ((pairSetoid P Q).symm hh) hz,
      fun hz=>(pairSetoid P Q).trans hh hz⟩
  let S : Setoid X:={
    r:=fun a b=>(F a↔F b) ∧ (F b→(pairSetoid G Q).r a b)
    iseqv:=by
      refine ⟨fun a=>⟨Iff.rfl,fun _=>(pairSetoid G Q).refl a⟩,?_,?_⟩
      · intro a b hab
        exact ⟨hab.1.symm,fun ha=>(pairSetoid G Q).symm (hab.2 (hab.1.mp ha))⟩
      · intro a b c hab hbc
        exact ⟨hab.1.trans hbc.1,fun hc=>(pairSetoid G Q).trans
          (hab.2 (hbc.1.mpr hc)) (hbc.2 hc)⟩ }
  have hPS : matchingSetoid P≤ S:=by
    intro a b hab
    rcases hab with rfl|rfl
    · exact S.refl _
    · refine ⟨hPz b,?_⟩
      intro hb
      rw [h b hb]
      exact (le_sup_left : matchingSetoid G≤ pairSetoid G Q) (Or.inr rfl)
  have hQS : matchingSetoid Q≤ S:=by
    intro a b hab
    rcases hab with rfl|rfl
    · exact S.refl _
    · exact ⟨hQz b,fun _=>(le_sup_right : matchingSetoid Q≤ pairSetoid G Q) (Or.inr rfl)⟩
  have hle : pairSetoid G Q≤ Setoid.ker F:=by
    apply sup_le
    · intro a b hab
      rcases hab with rfl|rfl
      · rfl
      · exact propext (hGz b)
    · intro a b hab
      rcases hab with rfl|rfl
      · rfl
      · exact propext (hQz b)
  apply Finset.ext
  intro z
  simp only [circleClassSlots,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hz
    exact ((sup_le hPS hQS) hz).2 ((pairSetoid P Q).refl x)
  · intro hz
    have hh:=hle hz
    change F z=F x at hh
    exact hh.mpr ((pairSetoid P Q).refl x)

 theorem original_circle_update_eq (P G Q : Wick.Pairing (id : X→ X)) (x : X) (K : Finset X)
    (h : ∀z,(pairSetoid P Q).r z x→ P.val z=G.val z) :
    circleUpdate P Q K x=circleUpdate G Q K x:=by
  rw [circleUpdate,circleUpdate,original_component_domain_eq P G Q x h]

end AlternatingSlots
end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `matching_canonical_recovery` -/

section

/-! # A terminating canonical alternating decoder on original slots

Every choice of a new frontier depends only on the already recovered
original domain. The initial record contains genuine anchor mates.
A quartic step records one other original mate; a circle step records
its actual continuation length and the exact entered-cycle address list.
The process terminates after at most the number of original slots. This
is a raw reconstruction theorem, with no assertion that its address
profile is bounded by a defect or that root records are free.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical
open MatchingFiber FiniteIncidence
variable {X R : Type*} [Fintype X] [Fintype R]
noncomputable local instance (Q : Wick.Pairing (id : X→ X)) : Fintype (Edge Q):=Fintype.ofFinite _

structure Data (X R : Type*) [Fintype X] [Fintype R] where
  row : X→ R
  angular : Wick.Pairing (id : X→ X)
  circle : Wick.Pairing (id : X→ X)
  badRows : Finset R
  chart : ∀r,r∉badRows→ QuarticRowPort≃{x : X //row x=r}
  chart_flip : ∀r hr p,(chart r hr (quarticRowPortFlip p)).val=angular.val (chart r hr p).val

noncomputable def anchors (D : Data X R) : Finset X:=Finset.univ.filter (fun x=>D.row x∈D.badRows)

def Valid (D : Data X R) (P : Wick.Pairing (id : X→ X)) : Prop:=
  ∀x,D.row x∉D.badRows→ P.val (D.angular.val x)=D.angular.val (P.val x)

def Covered (D : Data X R) : Prop:=
  ∀y : X,∃a∈anchors D,(Setoid.ker D.row ⊔ matchingSetoid D.circle).r a y

noncomputable def otherEntry (D : Data X R) (x : X) (hr : D.row x∉D.badRows) : X:=
  (D.chart (D.row x) hr (quarticRowPortShift ((D.chart (D.row x) hr).symm ⟨x,rfl⟩) (1,0))).val

 theorem row_extension (D : Data X R) (P G : Wick.Pairing (id : X→ X))
    (hP : Valid D P) (hG : Valid D G) (x : X) (hr : D.row x∉D.badRows)
    (hentry : P.val x=G.val x) (hother : P.val (otherEntry D x hr)=G.val (otherEntry D x hr))
    (z : X) (hz : D.row z=D.row x) : P.val z=G.val z:=by
  let e:=D.chart (D.row x) hr
  let p:=e.symm ⟨x,rfl⟩
  let a : QuarticRowPort→ X:=fun u=>(e (quarticRowPortShift p u)).val
  have h0 : a (0,0)=x:=by
    dsimp only [a]
    rw [quarticRowPortShift_zero]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x,rfl⟩)
  have h1 : a (1,0)=otherEntry D x hr:=rfl
  have hflip (u : QuarticRowPort) : a (quarticRowPortFlip u)=D.angular.val (a u):=by
    dsimp only [a]
    rw [quarticRowPortShift_flip]
    exact D.chart_flip _ hr _
  have hPa (u : QuarticRowPort) : P.val (a (quarticRowPortFlip u))=D.angular.val (P.val (a u)):=by
    rw [hflip]
    apply hP
    change D.row (e (quarticRowPortShift p u)).val∉D.badRows
    rw [(e (quarticRowPortShift p u)).property]
    exact hr
  have hGa (u : QuarticRowPort) : G.val (a (quarticRowPortFlip u))=D.angular.val (G.val (a u)):=by
    rw [hflip]
    apply hG
    change D.row (e (quarticRowPortShift p u)).val∉D.badRows
    rw [(e (quarticRowPortShift p u)).property]
    exact hr
  have hall (u : QuarticRowPort) : P.val (a u)=G.val (a u):=by
    rcases u with ⟨i,j⟩
    fin_cases i <;> fin_cases j
    · change P.val (a (0,0))=G.val (a (0,0))
      rw [h0]
      exact hentry
    · exact (hPa (0,0)).trans ((congrArg D.angular.val (by simpa only [h0] using hentry)).trans (hGa (0,0)).symm)
    · change P.val (a (1,0))=G.val (a (1,0))
      rw [h1]
      exact hother
    · exact (hPa (1,0)).trans ((congrArg D.angular.val (by simpa only [h1] using hother)).trans (hGa (1,0)).symm)
  let u:=(quarticRowPortShift p).symm (e.symm ⟨z,hz⟩)
  have hu : a u=z:=by
    dsimp only [a,u]
    rw [Equiv.apply_symm_apply]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
  exact hu ▸ hall u

noncomputable def circleSize (P Q : Wick.Pairing (id : X→ X)) (x : X) : ℕ:=
  (quotientPhysicalSupport (imageSetoid P (edgeOf Q)) (Quotient.mk _ (edgeOf Q x))).card

 theorem circleSize_ge_two_of_frontier (P Q : Wick.Pairing (id : X→ X)) (K : Finset X)
    (hK : MateClosed P K) (x : X) (hx : x∈K) (hq : Q.val x∉K) : 2≤ circleSize P Q x:=by
  let : Fintype (Edge Q):=Fintype.ofFinite _
  have hpos : 0< circleSize P Q x:=Finset.card_pos.mpr (quotientPhysicalSupport_nonempty _ _)
  by_contra hn
  have hc : circleSize P Q x=1:=by omega
  have hs:= (quotientPhysicalSupport_card_one_iff (imageSetoid P (edgeOf Q)) (edgeOf Q x)).mp hc
  have hm : edgeOf Q (P.val x)=edgeOf Q x:=hs _ (Relation.EqvGen.rel _ _ (EdgeStep.edge x))
  rcases (edgeOf_eq_iff Q (P.val x) x).mp hm with hh|hh
  · exact P.property.2 x hh
  · exact hq (hh ▸ hK x hx)

inductive Packet (X : Type*) where
  | row (target : X)
  | circle (continuation : ℕ) (targets : List X)
  deriving DecidableEq

def rowTargets : List (Packet X)→ List X
  | []=>[]
  | Packet.row x::L=>x::rowTargets L
  | Packet.circle _ _::L=>rowTargets L

def circleLengths : List (Packet X)→ List ℕ
  | []=>[]
  | Packet.row _::L=>circleLengths L
  | Packet.circle n _::L=>n::circleLengths L

def circleTargets : List (Packet X)→ List X
  | []=>[]
  | Packet.row _::L=>circleTargets L
  | Packet.circle _ xs::L=>xs++circleTargets L

/-- Packet kinds need no extra choices: the actual known domain selects them. -/
def record (L : List (Packet X)) : List X×(List ℕ×List X):=
  (rowTargets L,(circleLengths L,circleTargets L))

omit [Fintype X] in
private theorem record_row_cons_eq {a b : X} {L M : List (Packet X)}
    (h : record (Packet.row a::L)=record (Packet.row b::M)) :
    Packet.row a=Packet.row b ∧ record L=record M:=by
  change (a::rowTargets L,(circleLengths L,circleTargets L))=
    (b::rowTargets M,(circleLengths M,circleTargets M)) at h
  have hrow:=List.cons.inj (congrArg Prod.fst h)
  refine ⟨congrArg Packet.row hrow.1,?_⟩
  have hrest : (circleLengths L,circleTargets L)=(circleLengths M,circleTargets M):=
    congrArg (fun z : List X×(List ℕ×List X)=>z.2) h
  change (rowTargets L,(circleLengths L,circleTargets L))=(rowTargets M,(circleLengths M,circleTargets M))
  exact Prod.ext hrow.2 hrest

omit [Fintype X] in
private theorem record_circle_cons_eq {n m : ℕ} {xs ys : List X} {L M : List (Packet X)}
    (hxs : xs.length=n) (hys : ys.length=m)
    (h : record (Packet.circle n xs::L)=record (Packet.circle m ys::M)) :
    Packet.circle n xs=Packet.circle m ys ∧ record L=record M:=by
  change (rowTargets L,(n::circleLengths L,xs++circleTargets L))=
    (rowTargets M,(m::circleLengths M,ys++circleTargets M)) at h
  have hlen:=List.cons.inj (congrArg (fun z : List X×(List ℕ×List X)=>z.2.1) h)
  have hflat:=congrArg (fun z : List X×(List ℕ×List X)=>z.2.2) h
  have hsplit:=List.append_inj hflat (hxs.trans (hlen.1.trans hys.symm))
  refine ⟨congrArg₂ Packet.circle hlen.1 hsplit.1,?_⟩
  have hrows : rowTargets L=rowTargets M:=
    congrArg (fun z : List X×(List ℕ×List X)=>z.1) h
  change (rowTargets L,(circleLengths L,circleTargets L))=(rowTargets M,(circleLengths M,circleTargets M))
  exact Prod.ext hrows (Prod.ext hlen.2 hsplit.2)

noncomputable def frontier (D : Data X R) (hD : Covered D) (K : Finset X)
    (hA : anchors D⊆K) (hK : K≠Finset.univ) : X×X:=
  let h:=exists_original_frontier D.circle D.row (anchors D) K hA hD hK
  (Classical.choose h,Classical.choose (Classical.choose_spec h).2)

 theorem frontier_spec (D : Data X R) (hD : Covered D) (K : Finset X)
    (hA : anchors D⊆K) (hK : K≠Finset.univ) :
    (frontier D hD K hA hK).1∈K ∧ (frontier D hD K hA hK).2∉K ∧
      (D.row (frontier D hD K hA hK).1=D.row (frontier D hD K hA hK).2 ∨
       (frontier D hD K hA hK).2=D.circle.val (frontier D hD K hA hK).1):=by
  let h:=exists_original_frontier D.circle D.row (anchors D) K hA hD hK
  exact ⟨(Classical.choose_spec h).1,Classical.choose_spec (Classical.choose_spec h).2⟩

private theorem frontier_row_not_bad (D : Data X R) (K : Finset X) (hA : anchors D⊆K)
    (x y : X) (hy : y∉K) (hr : D.row x=D.row y) : D.row x∉D.badRows:=by
  intro hb
  apply hy
  apply hA
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr ▸ hb⟩

omit [Fintype R] in
noncomputable def encode (D : Data X R) (hD : Covered D) :
    (fuel : ℕ)→(P : Wick.Pairing (id : X→ X))→(K : Finset X)→
    (anchors D⊆K)→ MateClosed P K→ List (Packet X)
  | 0,_,_,_,_=>[]
  | fuel+1,P,K,hA,hclose=>
    if hK : K=Finset.univ then [] else
    let xy:=frontier D hD K hA hK
    let hp:=frontier_spec D hD K hA hK
    if hr : D.row xy.1=D.row xy.2 then
      let hb:=frontier_row_not_bad D K hA xy.1 xy.2 hp.2.1 hr
      Packet.row (P.val (otherEntry D xy.1 hb))::
        encode D hD fuel P (rowUpdate P D.row K (D.row xy.1))
          (hA.trans (rowUpdate_contains P D.row K _)) (rowUpdate_mateClosed P D.row K hclose _)
    else
      Packet.circle (circleSize P D.circle xy.1-2)
        (originalCircleTargets (circleSize P D.circle xy.1-2) P D.circle xy.1)::
        encode D hD fuel P (circleUpdate P D.circle K xy.1)
          (hA.trans Finset.subset_union_left) (circleUpdate_mateClosed P D.circle K hclose _)

 omit [Fintype R] in
 theorem row_update_eq (P G : Wick.Pairing (id : X→ X)) (f : X→ R) (K : Finset X) (r : R)
    (h : ∀z,f z=r→ P.val z=G.val z) : rowUpdate P f K r=rowUpdate G f K r:=by
  change K∪initial P (Finset.univ.filter (fun z=>f z=r))=
    K∪initial G (Finset.univ.filter (fun z=>f z=r))
  rw [initial_eq_of_known_mates P G _ (fun z hz=>h z (Finset.mem_filter.mp hz).2)]

 omit [Fintype R] in
 theorem row_update_mates_eq (P G : Wick.Pairing (id : X→ X)) (f : X→ R) (K : Finset X) (r : R)
    (hK : ∀z∈K,P.val z=G.val z) (h : ∀z,f z=r→ P.val z=G.val z) :
    ∀z∈rowUpdate P f K r,P.val z=G.val z:=by
  intro z hz
  rcases Finset.mem_union.mp hz with hz|hz
  · exact hK z hz
  · exact initial_mates_eq P G _ (fun y hy=>h y (Finset.mem_filter.mp hy).2) z hz

 theorem encode_profile_recovery (D : Data X R) (hD : Covered D) (fuel : ℕ)
    (P G : Wick.Pairing (id : X→ X)) (hP : Valid D P) (hG : Valid D G)
    (K : Finset X) (hA : anchors D⊆K) (hKP : MateClosed P K) (hKG : MateClosed G K)
    (hcap : Fintype.card X≤ K.card+fuel) (hknown : ∀z∈K,P.val z=G.val z)
    (hcode : record (encode D hD fuel P K hA hKP)=record (encode D hD fuel G K hA hKG)) : P=G:=by
  induction fuel generalizing K with
  | zero=>
    have hKU : K=Finset.univ:=by
      apply Finset.eq_univ_of_card
      have hu:=Finset.card_le_univ K
      omega
    apply Subtype.ext
    apply Equiv.ext
    intro z
    exact hknown z (by simpa only [hKU] using Finset.mem_univ z)
  | succ fuel ih=>
    by_cases hKU : K=Finset.univ
    · apply Subtype.ext
      apply Equiv.ext
      intro z
      exact hknown z (by simpa only [hKU] using Finset.mem_univ z)
    have hp:=frontier_spec D hD K hA hKU
    change (frontier D hD K hA hKU).1∈K ∧ (frontier D hD K hA hKU).2∉K ∧ (D.row (frontier D hD K hA hKU).1=D.row (frontier D hD K hA hKU).2 ∨ (frontier D hD K hA hKU).2=D.circle.val (frontier D hD K hA hKU).1) at hp
    by_cases hr : D.row (frontier D hD K hA hKU).1=D.row (frontier D hD K hA hKU).2
    · let hb:=frontier_row_not_bad D K hA (frontier D hD K hA hKU).1 (frontier D hD K hA hKU).2 hp.2.1 hr
      have hr' : D.row (frontier D hD K hA hKU).1=D.row (frontier D hD K hA hKU).2:=hr
      have hh:=hcode
      simp only [encode,dite_eq_right hKU,dite_eq_left hr'] at hh
      have hh:=record_row_cons_eq hh
      have hother : P.val (otherEntry D (frontier D hD K hA hKU).1 hb)=G.val (otherEntry D (frontier D hD K hA hKU).1 hb):=by
        exact Packet.row.inj hh.1
      have hall : ∀z,D.row z=D.row (frontier D hD K hA hKU).1→ P.val z=G.val z:=
        row_extension D P G hP hG (frontier D hD K hA hKU).1 hb (hknown _ hp.1) hother
      have hupdate:=row_update_eq P G D.row K (D.row (frontier D hD K hA hKU).1) hall
      have hm:=row_update_mates_eq P G D.row K (D.row (frontier D hD K hA hKU).1) hknown hall
      have hlt:=rowUpdate_card_gt P D.row K (D.row (frontier D hD K hA hKU).1) (frontier D hD K hA hKU).2 hp.2.1 hr.symm
      have hKG' : MateClosed G (rowUpdate P D.row K (D.row (frontier D hD K hA hKU).1)):=by
        rw [hupdate]
        exact rowUpdate_mateClosed G D.row K hKG _
      have hcap' : Fintype.card X≤(rowUpdate P D.row K (D.row (frontier D hD K hA hKU).1)).card+fuel:=by omega
      have htail : record (encode D hD fuel P (rowUpdate P D.row K (D.row (frontier D hD K hA hKU).1))
          (hA.trans (rowUpdate_contains P D.row K _)) (rowUpdate_mateClosed P D.row K hKP _))=
        record (encode D hD fuel G (rowUpdate P D.row K (D.row (frontier D hD K hA hKU).1))
          (hA.trans (rowUpdate_contains P D.row K _))
          hKG'):=by
        simpa only [hupdate] using hh.2
      exact ih (rowUpdate P D.row K (D.row (frontier D hD K hA hKU).1)) (hA.trans (rowUpdate_contains P D.row K _))
        (rowUpdate_mateClosed P D.row K hKP _)
        hKG'
        hcap' hm htail
    · have hq : (frontier D hD K hA hKU).2=D.circle.val (frontier D hD K hA hKU).1:=hp.2.2.resolve_left hr
      have hqp : D.circle.val (frontier D hD K hA hKU).1∉K:=hq ▸ hp.2.1
      have hsP:=circleSize_ge_two_of_frontier P D.circle K hKP (frontier D hD K hA hKU).1 hp.1 hqp
      have hsG:=circleSize_ge_two_of_frontier G D.circle K hKG (frontier D hD K hA hKU).1 hp.1 hqp
      have hr' : ¬D.row (frontier D hD K hA hKU).1=D.row (frontier D hD K hA hKU).2:=hr
      have hh:=hcode
      simp only [encode,dite_eq_right hKU,dite_eq_right hr'] at hh
      have hh:=record_circle_cons_eq (originalCircleTargets_length _ _ _ _)
        (originalCircleTargets_length _ _ _ _) hh
      have hrecord:=Packet.circle.inj hh.1
      have hsize : circleSize P D.circle (frontier D hD K hA hKU).1=circleSize G D.circle (frontier D hD K hA hKU).1:=by omega
      have hnP : circleSize P D.circle (frontier D hD K hA hKU).1=(circleSize P D.circle (frontier D hD K hA hKU).1-2)+2:=by omega
      have hnG : circleSize G D.circle (frontier D hD K hA hKU).1=(circleSize P D.circle (frontier D hD K hA hKU).1-2)+2:=by omega
      have htargets : originalCircleTargets (circleSize P D.circle (frontier D hD K hA hKU).1-2) P D.circle (frontier D hD K hA hKU).1=
          originalCircleTargets (circleSize P D.circle (frontier D hD K hA hKU).1-2) G D.circle (frontier D hD K hA hKU).1:=by
        simpa only [hsize] using hrecord.2
      have hall : ∀z,(pairSetoid P D.circle).r z (frontier D hD K hA hKU).1→ P.val z=G.val z:=
        original_circle_record_ext _ P G D.circle (frontier D hD K hA hKU).1 hnP hnG (hknown _ hp.1) htargets
      have hupdate:=original_circle_update_eq P G D.circle (frontier D hD K hA hKU).1 K hall
      have hm : ∀z∈circleUpdate P D.circle K (frontier D hD K hA hKU).1,P.val z=G.val z:=by
        intro z hz
        rcases Finset.mem_union.mp hz with hz|hz
        · exact hknown z hz
        · exact hall z (Finset.mem_filter.mp hz).2
      have hlt:=circleUpdate_card_gt P D.circle K (frontier D hD K hA hKU).1 hqp
      have hKG' : MateClosed G (circleUpdate P D.circle K (frontier D hD K hA hKU).1):=by
        rw [hupdate]
        exact circleUpdate_mateClosed G D.circle K hKG _
      have hcap' : Fintype.card X≤(circleUpdate P D.circle K (frontier D hD K hA hKU).1).card+fuel:=by omega
      have htail : record (encode D hD fuel P (circleUpdate P D.circle K (frontier D hD K hA hKU).1)
          (hA.trans Finset.subset_union_left) (circleUpdate_mateClosed P D.circle K hKP _))=
        record (encode D hD fuel G (circleUpdate P D.circle K (frontier D hD K hA hKU).1)
          (hA.trans Finset.subset_union_left)
          hKG'):=by
        simpa only [hupdate] using hh.2
      exact ih (circleUpdate P D.circle K (frontier D hD K hA hKU).1) (hA.trans Finset.subset_union_left)
        (circleUpdate_mateClosed P D.circle K hKP _)
        hKG'
        hcap' hm htail

/-- The actual initial anchor mates and the bounded canonical trace recover P. -/
 theorem initial_encode_injective (D : Data X R) (hD : Covered D)
    (P G : Wick.Pairing (id : X→ X)) (hP : Valid D P) (hG : Valid D G)
    (hanchor : ∀x∈anchors D,P.val x=G.val x)
    (hcode : record (encode D hD (Fintype.card X) P (initial P (anchors D))
      (initial_contains P _) (initial_mateClosed P _))=
      record (encode D hD (Fintype.card X) G (initial G (anchors D))
      (initial_contains G _) (initial_mateClosed G _))) : P=G:=by
  have hinit:=initial_eq_of_known_mates P G (anchors D) hanchor
  apply encode_profile_recovery D hD (Fintype.card X) P G hP hG (initial P (anchors D))
    (initial_contains P _) (initial_mateClosed P _)
    (by rw [hinit];exact initial_mateClosed G _) (by omega)
    (initial_mates_eq P G (anchors D) hanchor)
  simpa only [hinit] using hcode

end Canonical
end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots

end
