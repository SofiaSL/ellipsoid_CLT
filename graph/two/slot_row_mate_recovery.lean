import graph.matching.fiber_uncut_row_label
import graph.wick.matching_edge_chart
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import graph.pointed_label_gluing

/-!
# Slot row mate recovery

This module collects the following parts, each in its own section:

- `matching_angular_quotient`: The actual angle-port matching of commuting original matchings
- `matching_no_common_mate_count`: Two original matchings without a shared mate have four-slot components
- `matching_large_component_support`: Actual slots outside four-point PT components have finite excess mass
- `matching_closed_fiber_excess`: Genuine closed-fiber restrictions of two original involutions. Their actual component cardinalities are even; all excess estimates below are finite sums of these literal fiber sizes, with no cycle ora
- `matching_closed_component_fiber`: Exact transport of a whole PT component through an actual closed physical fiber. Every global path stays in the fiber by its two original mate invariances. The inverse retains the literal original ver
- `matching_closed_fiber_excess_sum`: The exact additive PT excess over actual invariant function fibers. The sigma quotient equivalence reconstructs every original component, including empty fibers, without a coverage or component-count 
- `slot_row_mate_recovery`: A literal two-slot physical row needs only one entering mate. Once both actual matchings commute with the fixed angular involution at that entry, its other mate is forced. No row ordering or recovery 
-/

/-! ## `matching_angular_quotient` -/

section

/-! # The actual angle-port matching of commuting original matchings

The quotient uses the original T edges, not an independent graph code.
P descends by actual commutation and has no fixed angle when P and T
have no common original mate. Original P is recovered from that angle
matching and one genuine endpoint bit. Physical row kernels and degrees
are transported exactly, including six/eight-slot source roots.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AngularQuotient
open MatchingFiber FiniteIncidence
variable {X R : Type*}

noncomputable def mate (P T : Wick.Pairing (id : X→ X))
    (hc : ∀x,P.val (T.val x)=T.val (P.val x)) : Edge T→ Edge T:=
  Quotient.lift (fun x=>edgeOf T (P.val x)) (by
    intro x y h
    rcases h with h|h
    · exact congrArg (fun x=>edgeOf T (P.val x)) h
    · rw [h,hc,edgeOf_mate])

 theorem mate_edge (P T : Wick.Pairing (id : X→ X))
    (hc : ∀x,P.val (T.val x)=T.val (P.val x)) (x : X) :
    mate P T hc (edgeOf T x)=edgeOf T (P.val x):=rfl

 theorem mate_involutive (P T : Wick.Pairing (id : X→ X))
    (hc : ∀x,P.val (T.val x)=T.val (P.val x)) : Function.Involutive (mate P T hc):=by
  intro e
  induction e using Quotient.inductionOn with
  | h x=>exact congrArg (edgeOf T) (P.property.1 x)

 theorem mate_ne (P T : Wick.Pairing (id : X→ X))
    (hc : ∀x,P.val (T.val x)=T.val (P.val x)) (hn : ∀x,P.val x≠T.val x) (e : Edge T) :
    mate P T hc e≠e:=by
  induction e using Quotient.inductionOn with
  | h x=>
    intro h
    rcases (edgeOf_eq_iff T (P.val x) x).mp h with he|he
    · exact P.property.2 x he
    · exact hn x he

noncomputable def pairing (P T : Wick.Pairing (id : X→ X))
    (hc : ∀x,P.val (T.val x)=T.val (P.val x)) (hn : ∀x,P.val x≠T.val x) :
    Wick.Pairing (id : Edge T→ Edge T):=
  ⟨(mate_involutive P T hc).toPerm (mate P T hc),mate_involutive P T hc,mate_ne P T hc hn⟩

 theorem pairing_edge (P T : Wick.Pairing (id : X→ X))
    (hc : ∀x,P.val (T.val x)=T.val (P.val x)) (hn : ∀x,P.val x≠T.val x) (x : X) :
    (pairing P T hc hn).val (edgeOf T x)=edgeOf T (P.val x):=rfl

noncomputable def portBit (P T : Wick.Pairing (id : X→ X)) (e : Edge T) : Fin 2:=
  ((endpointsEquiv T).symm (P.val (endpoint0 T e))).2

 theorem mate_endpoint0 (P T : Wick.Pairing (id : X→ X))
    (hc : ∀x,P.val (T.val x)=T.val (P.val x)) (e : Edge T) :
    endpoint T (mate P T hc e) (portBit P T e)=P.val (endpoint0 T e):=by
  have he:= (endpointsEquiv T).apply_symm_apply (P.val (endpoint0 T e))
  change endpoint T (edgeOf T (P.val (endpoint0 T e))) (portBit P T e)=P.val (endpoint0 T e) at he
  have hm : mate P T hc e=edgeOf T (P.val (endpoint0 T e)):=
    (congrArg (mate P T hc) (edgeOf_endpoint0 T e)).symm.trans (mate_edge P T hc _)
  exact hm.symm ▸ he

 theorem original_matching_ext (P G T : Wick.Pairing (id : X→ X))
    (hP : ∀x,P.val (T.val x)=T.val (P.val x))
    (hG : ∀x,G.val (T.val x)=T.val (G.val x))
    (hm : mate P T hP=mate G T hG) (hb : portBit P T=portBit G T) : P=G:=by
  have h0 (e : Edge T) : P.val (endpoint0 T e)=G.val (endpoint0 T e):=by
    exact (mate_endpoint0 P T hP e).symm.trans
      ((congrArg₂ (endpoint T) (congrFun hm e) (congrFun hb e)).trans (mate_endpoint0 G T hG e))
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rcases (edgeOf_eq_iff_endpoints T x (edgeOf T x)).mp rfl with he|he
  · exact he ▸ h0 (edgeOf T x)
  · rw [he]
    change P.val (T.val (endpoint0 T (edgeOf T x)))=G.val (T.val (endpoint0 T (edgeOf T x)))
    rw [hP,hG,h0]

noncomputable def row (T : Wick.Pairing (id : X→ X)) (f : X→ R) (e : Edge T) : R:=f (endpoint0 T e)

 theorem row_edge (T : Wick.Pairing (id : X→ X)) (f : X→ R)
    (hT : ∀x,f (T.val x)=f x) (x : X) : row T f (edgeOf T x)=f x:=by
  rcases (edgeOf_eq_iff T (endpoint0 T (edgeOf T x)) x).mp (edgeOf_endpoint0 T _) with he|he
  · exact congrArg f he
  · exact (congrArg f he).trans (hT x)

 theorem row_mate (P T : Wick.Pairing (id : X→ X))
    (hc : ∀x,P.val (T.val x)=T.val (P.val x)) (f : X→ R)
    (hT : ∀x,f (T.val x)=f x) (e : Edge T) :
    row T f (mate P T hc e)=f (P.val (endpoint0 T e)):=by
  have hm : mate P T hc e=edgeOf T (P.val (endpoint0 T e)):=
    (congrArg (mate P T hc) (edgeOf_endpoint0 T e)).symm.trans (mate_edge P T hc _)
  rw [hm,row_edge T f hT]

 theorem rowSetoid_eq (P T : Wick.Pairing (id : X→ X))
    (hc : ∀x,P.val (T.val x)=T.val (P.val x)) (hn : ∀x,P.val x≠T.val x)
    (f : X→ R) (hT : ∀x,f (T.val x)=f x) :
    imageSetoid (pairing P T hc hn) (row T f)=imageSetoid P f:=by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge e=>
      change (imageSetoid P f).r (row T f (mate P T hc e)) (f (endpoint0 T e))
      rw [row_mate P T hc f hT]
      exact Relation.EqvGen.rel _ _ (EdgeStep.edge (endpoint0 T e))
  · apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge x=>
      have he : (imageSetoid (pairing P T hc hn) (row T f)).r
          (row T f ((pairing P T hc hn).val (edgeOf T x))) (row T f (edgeOf T x)):=
        Relation.EqvGen.rel _ _ (EdgeStep.edge (edgeOf T x))
      simpa only [pairing_edge,row_edge T f hT] using he

noncomputable def rowSlotEquiv (T : Wick.Pairing (id : X→ X)) (f : X→ R)
    (hT : ∀x,f (T.val x)=f x) (r : R) :
    {x : X //f x=r}≃({e : Edge T //row T f e=r}×Fin 2) where
  toFun x:=(⟨edgeOf T x.val,(row_edge T f hT x.val).trans x.property⟩,
    ((endpointsEquiv T).symm x.val).2)
  invFun e:=⟨endpoint T e.1.val e.2,by
    have h:=row_edge T f hT (endpoint T e.1.val e.2)
    rw [edgeOf_endpoint] at h
    exact h.symm.trans e.1.property⟩
  left_inv x:=by
    apply Subtype.ext
    exact (endpointsEquiv T).apply_symm_apply x.val
  right_inv e:=by
    apply Prod.ext
    · apply Subtype.ext
      exact edgeOf_endpoint T e.1.val e.2
    · exact congrArg (fun z : Edge T×Fin 2=>z.2) ((endpointsEquiv T).symm_apply_apply (e.1.val,e.2))

 theorem rowSlot_card [Finite X] (T : Wick.Pairing (id : X→ X)) (f : X→ R)
    (hT : ∀x,f (T.val x)=f x) (r : R) :
    Nat.card {x : X //f x=r}=2*Nat.card {e : Edge T //row T f e=r}:=by
  rw [Nat.card_congr (rowSlotEquiv T f hT r),Nat.card_prod,Nat.card_fin,Nat.mul_comm]

end EllipsoidFitting.Graph.MatchingEdges.AngularQuotient

end

/-! ## `matching_no_common_mate_count` -/

section

/-! # Two original matchings without a shared mate have four-slot components

The four distinct literal slots v, Pv, Tv, PTv lie in the same actual
joint matching quotient. Summing those genuine fiber lower bounds gives
the exact component count, without a cycle-length oracle.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
variable {V : Type*} [Fintype V]

noncomputable local instance twoMatchingNoCommonQuotientFintype (r : Setoid V) :
    Fintype (Quotient r):=Fintype.ofFinite _

 theorem matching_join_fiber_card_ge_four
    (P T : Wick.Pairing (id : V→ V)) (hPT : ∀v,P.val v≠T.val v)
    (C : Quotient (matchingSetoid P ⊔ matchingSetoid T)) :
    4≤ Nat.card {v : V //Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) v=C}:=by
  classical
  let v:=C.out
  let S : Finset V:={v,P.val v,T.val v,P.val (T.val v)}
  have hp : P.val v≠v:=P.property.2 v
  have ht : T.val v≠v:=T.property.2 v
  have hpt : P.val v≠T.val v:=hPT v
  have hpTv : P.val (T.val v)≠v:=by
    intro h
    have hh:=congrArg P.val h
    rw [P.property.1] at hh
    exact hpt hh.symm
  have hpTp : P.val (T.val v)≠P.val v:=fun h=>ht (P.val.injective h)
  have hpTt : P.val (T.val v)≠T.val v:=P.property.2 _
  have hs : S.card=4:=by
    simp [S,hpt,Ne.symm hp,Ne.symm ht,
      Ne.symm hpTv,Ne.symm hpTp,Ne.symm hpTt]
  have hv : Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) v=C:=Quotient.out_eq C
  have hP (x : V) : Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) (P.val x)=
      Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) x:=
    Quotient.sound ((le_sup_left : matchingSetoid P ≤ matchingSetoid P ⊔ matchingSetoid T) (Or.inr rfl))
  have hT (x : V) : Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) (T.val x)=
      Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) x:=
    Quotient.sound ((le_sup_right : matchingSetoid T ≤ matchingSetoid P ⊔ matchingSetoid T) (Or.inr rfl))
  have hsub : S⊆Finset.univ.filter (fun x=>Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) x=C):=by
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hP v).trans hv⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hT v).trans hv⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hP (T.val v)).trans ((hT v).trans hv)⟩
  have hc:=Finset.card_le_card hsub
  rw [hs] at hc
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using hc

 theorem four_mul_matching_join_classes_le_slots
    (P T : Wick.Pairing (id : V→ V)) (hPT : ∀v,P.val v≠T.val v) :
    4*Nat.card (Quotient (matchingSetoid P ⊔ matchingSetoid T))≤ Nat.card V:=by
  classical
  have hs:=Finset.sum_le_sum (s:=Finset.univ)
    (fun C (_ : C∈(Finset.univ : Finset (Quotient (matchingSetoid P ⊔ matchingSetoid T))))=>
      matching_join_fiber_card_ge_four P T hPT C)
  have hcard : (∑C : Quotient (matchingSetoid P ⊔ matchingSetoid T),
      Nat.card {v : V //Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) v=C})=Nat.card V:=by
    simpa only [Nat.card_sigma] using Nat.card_congr
      (Equiv.sigmaFiberEquiv (fun v : V=>Quotient.mk (matchingSetoid P ⊔ matchingSetoid T) v))
  rw [hcard] at hs
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,Nat.mul_comm,Nat.cast_id] at hs
  exact hs

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `matching_large_component_support` -/

section

/-! # Actual slots outside four-point PT components have finite excess mass

Every PT fiber has at least four original slots. A larger fiber is
charged directly to its genuine excess, with a conservative factor five.
On a four-point fiber the two literal involutions commute.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber
variable {V : Type*} [Fintype V]

noncomputable local instance largePairQuotientFintype (r : Setoid V) : Fintype (Quotient r):=
  Fintype.ofFinite _

noncomputable def matchingPairComponentCard (P T : Wick.Pairing (id : V→ V))
    (C : Quotient (pairSetoid P T)) : ℕ:=
  Nat.card {x : V //Quotient.mk (pairSetoid P T) x=C}

noncomputable def largePairComponents (P T : Wick.Pairing (id : V→ V)) :
    Finset (Quotient (pairSetoid P T)):=
  Finset.univ.filter (fun C=>4 < matchingPairComponentCard P T C)

noncomputable def largePairSlots (P T : Wick.Pairing (id : V→ V)) : Finset V:=
  Finset.univ.filter (fun x=>Quotient.mk (pairSetoid P T) x∈largePairComponents P T)

 theorem largePairSlots_card_eq_sum (P T : Wick.Pairing (id : V→ V)) :
    (largePairSlots P T).card=∑C∈largePairComponents P T,matchingPairComponentCard P T C:=by
  classical
  have h:=Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset V)
    (largePairComponents P T) (fun x=>Quotient.mk (pairSetoid P T) x)
  symm
  simpa only [matchingPairComponentCard,largePairSlots,Nat.card_eq_fintype_card,Fintype.card_subtype] using h

 theorem largePairSlots_card_add_twenty_components_le_five_slots
    (P T : Wick.Pairing (id : V→ V)) (hPT : ∀x,P.val x≠T.val x) :
    (largePairSlots P T).card+20*Nat.card (Quotient (pairSetoid P T))≤5*Nat.card V:=by
  classical
  have hb (C : Quotient (pairSetoid P T)) :
      (if C∈largePairComponents P T then matchingPairComponentCard P T C else 0)+20≤
        5*matchingPairComponentCard P T C:=by
    have hfour:=matching_join_fiber_card_ge_four P T hPT C
    change 4 ≤ matchingPairComponentCard P T C at hfour
    by_cases hc : C∈largePairComponents P T
    · have hlarge:=(Finset.mem_filter.mp hc).2
      rw [ite_eq_left hc]
      omega
    · rw [ite_eq_right hc]
      omega
  have hs:=Finset.sum_le_sum (s:=Finset.univ)
    (fun C (_ : C∈(Finset.univ : Finset (Quotient (pairSetoid P T))))=>hb C)
  have hlarge : (∑C : Quotient (pairSetoid P T),
      if C∈largePairComponents P T then matchingPairComponentCard P T C else 0)=
        (largePairSlots P T).card:=by
    rw [Finset.sum_ite_mem_eq]
    exact (largePairSlots_card_eq_sum P T).symm
  have htotal : (∑C : Quotient (pairSetoid P T),matchingPairComponentCard P T C)=Nat.card V:=by
    simpa only [matchingPairComponentCard,Nat.card_sigma] using Nat.card_congr
      (Equiv.sigmaFiberEquiv (fun x : V=>Quotient.mk (pairSetoid P T) x))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.cast_id,←Nat.card_eq_fintype_card] at hs
  rw [hlarge,←Finset.mul_sum,htotal] at hs
  omega

 theorem pairComponent_card_four_commute
    (P T : Wick.Pairing (id : V→ V)) (hPT : ∀x,P.val x≠T.val x) (x : V)
    (hc : matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) x)=4) :
    P.val (T.val x)=T.val (P.val x):=by
  classical
  let S : Finset V:={x,P.val x,T.val x,P.val (T.val x)}
  let C:=Quotient.mk (pairSetoid P T) x
  have hp : P.val x≠x:=P.property.2 x
  have ht : T.val x≠x:=T.property.2 x
  have hpt : P.val x≠T.val x:=hPT x
  have hpTx : P.val (T.val x)≠x:=by
    intro h
    have hh:=congrArg P.val h
    rw [P.property.1] at hh
    exact hpt hh.symm
  have hpTp : P.val (T.val x)≠P.val x:=fun h=>ht (P.val.injective h)
  have hpTt : P.val (T.val x)≠T.val x:=P.property.2 _
  have hS : S.card=4:=by
    simp [S,hpt,Ne.symm hp,Ne.symm ht,
      Ne.symm hpTx,Ne.symm hpTp,Ne.symm hpTt]
  have hP (z : V) : Quotient.mk (pairSetoid P T) (P.val z)=Quotient.mk (pairSetoid P T) z:=
    Quotient.sound ((le_sup_left : matchingSetoid P ≤ pairSetoid P T) (Or.inr rfl))
  have hT (z : V) : Quotient.mk (pairSetoid P T) (T.val z)=Quotient.mk (pairSetoid P T) z:=
    Quotient.sound ((le_sup_right : matchingSetoid T ≤ pairSetoid P T) (Or.inr rfl))
  have hsub : S⊆Finset.univ.filter (fun z=>Quotient.mk (pairSetoid P T) z=C):=by
    intro z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP x⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT x⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hP (T.val x)).trans (hT x)⟩
  have hcard : (Finset.univ.filter (fun z=>Quotient.mk (pairSetoid P T) z=C)).card=4:=by
    simpa only [matchingPairComponentCard,Nat.card_eq_fintype_card,Fintype.card_subtype] using hc
  have heq : S=Finset.univ.filter (fun z=>Quotient.mk (pairSetoid P T) z=C):=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : T.val (P.val x)∈S:=by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hT (P.val x)).trans (hP x)⟩
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with h|h|h|h
  · have hh:=congrArg T.val h
    rw [T.property.1] at hh
    exact (hpt hh).elim
  · exact (T.property.2 _ h).elim
  · exact (hp (T.val.injective h)).elim
  · exact h.symm

 theorem pairMatchings_commute_of_not_mem_largePairSlots
    (P T : Wick.Pairing (id : V→ V)) (hPT : ∀x,P.val x≠T.val x) (x : V)
    (hx : x∉largePairSlots P T) : P.val (T.val x)=T.val (P.val x):=by
  classical
  have hn : ¬4 < matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) x):=by
    intro h
    apply hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have hfour:=matching_join_fiber_card_ge_four P T hPT (Quotient.mk (pairSetoid P T) x)
  apply pairComponent_card_four_commute P T hPT x
  change 4 ≤ matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) x) at hfour
  omega

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `matching_closed_fiber_excess` -/

section

/-! Genuine closed-fiber restrictions of two original involutions.
Their actual component cardinalities are even; all excess estimates below
are finite sums of these literal fiber sizes, with no cycle oracle. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber
variable {V C : Type*}

noncomputable def closedFiberMatching (P : Wick.Pairing (id : V→ V))
    (f : V→ C) (hP : ∀v,f (P.val v)=f v) (c : C) :
    Wick.Pairing (id : {v : V //f v=c}→{v : V //f v=c}):=by
  let g : {v : V //f v=c}→{v : V //f v=c}:=fun v=>⟨P.val v.val,(hP v.val).trans v.property⟩
  have hg : ∀v,g (g v)=v:=fun v=>Subtype.ext (P.property.1 v.val)
  exact ⟨⟨g,g,hg,hg⟩,hg,fun v h=>P.property.2 v.val (congrArg Subtype.val h)⟩

 theorem closedFiberMatching_val (P : Wick.Pairing (id : V→ V))
    (f : V→ C) (hP : ∀v,f (P.val v)=f v) (c : C) (v : {v : V //f v=c}) :
    ((closedFiberMatching P f hP c).val v).val=P.val v.val:=rfl

 theorem closedFiberPairSetoid_eq_comap (P T : Wick.Pairing (id : V→ V))
    (f : V→ C) (hP : ∀v,f (P.val v)=f v) (hT : ∀v,f (T.val v)=f v) (c : C) :
    pairSetoid (closedFiberMatching P f hP c) (closedFiberMatching T f hT c)=
      (pairSetoid P T).comap (Subtype.val : {v : V //f v=c}→ V):=by
  let A:={v : V //f v=c}
  let r:=pairSetoid (closedFiberMatching P f hP c) (closedFiberMatching T f hT c)
  let L : V→ Option (Quotient r):=fun v=>if h : f v=c then some (Quotient.mk r ⟨v,h⟩) else none
  have hLP (v : V) : L (P.val v)=L v:=by
    by_cases hv : f v=c
    · have hp : f (P.val v)=c:=(hP v).trans hv
      simp only [L,dite_eq_left hv,dite_eq_left hp]
      apply congrArg some
      exact Quotient.sound ((le_sup_left : matchingSetoid (closedFiberMatching P f hP c)≤ r) (Or.inr rfl))
    · have hp : f (P.val v)≠c:=fun h=>hv ((hP v).symm.trans h)
      simp only [L,dite_eq_right hv,dite_eq_right hp]
  have hLT (v : V) : L (T.val v)=L v:=by
    by_cases hv : f v=c
    · have ht : f (T.val v)=c:=(hT v).trans hv
      simp only [L,dite_eq_left hv,dite_eq_left ht]
      apply congrArg some
      exact Quotient.sound ((le_sup_right : matchingSetoid (closedFiberMatching T f hT c)≤ r) (Or.inr rfl))
    · have ht : f (T.val v)≠c:=fun h=>hv ((hT v).symm.trans h)
      simp only [L,dite_eq_right hv,dite_eq_right ht]
  have hle : pairSetoid P T≤ Setoid.ker L:=by
    apply sup_le
    · rintro x y (h|h)
      · exact congrArg L h
      · exact (congrArg L h).trans (hLP y)
    · rintro x y (h|h)
      · exact congrArg L h
      · exact (congrArg L h).trans (hLT y)
  apply le_antisymm
  · apply sup_le
    · rintro x y (h|h)
      · subst y
        exact (pairSetoid P T).refl x.val
      · exact (le_sup_left : matchingSetoid P≤ pairSetoid P T) (Or.inr (congrArg Subtype.val h))
    · rintro x y (h|h)
      · subst y
        exact (pairSetoid P T).refl x.val
      · exact (le_sup_right : matchingSetoid T≤ pairSetoid P T) (Or.inr (congrArg Subtype.val h))
  · intro x y h
    have hh : L x.val=L y.val:=hle h
    simp only [L,dite_eq_left x.property,dite_eq_left y.property] at hh
    exact Quotient.exact (Option.some.inj hh)

 theorem pairClass_mate (P T : Wick.Pairing (id : V→ V)) (v : V) :
    Quotient.mk (pairSetoid P T) (P.val v)=Quotient.mk (pairSetoid P T) v:=
  Quotient.sound ((le_sup_left : matchingSetoid P≤ pairSetoid P T) (Or.inr rfl))

 theorem pairClass_angular (P T : Wick.Pairing (id : V→ V)) (v : V) :
    Quotient.mk (pairSetoid P T) (T.val v)=Quotient.mk (pairSetoid P T) v:=
  Quotient.sound ((le_sup_right : matchingSetoid T≤ pairSetoid P T) (Or.inr rfl))

section Finite
variable [Fintype V]
noncomputable local instance closedExcessQuotientFintype (r : Setoid V) : Fintype (Quotient r):=
  Fintype.ofFinite _

 theorem matchingPairComponentCard_even (P T : Wick.Pairing (id : V→ V))
    (q : Quotient (pairSetoid P T)) : ∃n : ℕ,matchingPairComponentCard P T q=2*n:=by
  let E:=closedFiberMatching P (Quotient.mk (pairSetoid P T)) (pairClass_mate P T) q
  have h:=twice_edge_card E
  exact ⟨Nat.card (Edge E),h.symm⟩

 theorem matchingPairComponentCard_ge_six_of_large (P T : Wick.Pairing (id : V→ V))
    (q : Quotient (pairSetoid P T)) (hq : 4< matchingPairComponentCard P T q) :
    6≤ matchingPairComponentCard P T q:=by
  obtain ⟨n,hn⟩:=matchingPairComponentCard_even P T q
  omega

noncomputable def matchingPairExcess (P T : Wick.Pairing (id : V→ V)) : ℤ:=
  (Nat.card V : ℤ)-4*(Nat.card (Quotient (pairSetoid P T)) : ℤ)

 theorem matchingPairExcess_eq_sum (P T : Wick.Pairing (id : V→ V)) :
    matchingPairExcess P T=∑q : Quotient (pairSetoid P T),((matchingPairComponentCard P T q : ℤ)-4):=by
  have hc : (∑q : Quotient (pairSetoid P T),matchingPairComponentCard P T q)=Nat.card V:=by
    simpa only [matchingPairComponentCard,Nat.card_sigma] using Nat.card_congr
      (Equiv.sigmaFiberEquiv (Quotient.mk (pairSetoid P T)))
  unfold matchingPairExcess
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ←Nat.cast_sum,hc,←Nat.card_eq_fintype_card]
  ring

 theorem matchingPairExcess_ge_sum_on (P T : Wick.Pairing (id : V→ V))
    (hPT : ∀v,P.val v≠T.val v) (F : Finset (Quotient (pairSetoid P T))) :
    (∑q∈F,((matchingPairComponentCard P T q : ℤ)-4))≤ matchingPairExcess P T:=by
  rw [matchingPairExcess_eq_sum]
  have hnon (q : Quotient (pairSetoid P T)) : 0≤ (matchingPairComponentCard P T q : ℤ)-4:=by
    have h:=matching_join_fiber_card_ge_four P T hPT q
    change 4≤ matchingPairComponentCard P T q at h
    omega
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) (fun q _ _=>hnon q)

 theorem matchingPairExcess_nonneg (P T : Wick.Pairing (id : V→ V))
    (hPT : ∀v,P.val v≠T.val v) : 0≤ matchingPairExcess P T:=by
  simpa only [Finset.sum_empty] using matchingPairExcess_ge_sum_on P T hPT ∅

 theorem matchingPairExcess_ge_component (P T : Wick.Pairing (id : V→ V))
    (hPT : ∀v,P.val v≠T.val v) (q : Quotient (pairSetoid P T)) :
    (matchingPairComponentCard P T q : ℤ)-4≤ matchingPairExcess P T:=by
  simpa only [Finset.sum_singleton] using matchingPairExcess_ge_sum_on P T hPT {q}

 theorem matchingPairExcess_ge_four_of_two_large (P T : Wick.Pairing (id : V→ V))
    (hPT : ∀v,P.val v≠T.val v) (q r : Quotient (pairSetoid P T))
    (hne : q≠r) (hq : 4< matchingPairComponentCard P T q) (hr : 4< matchingPairComponentCard P T r) :
    4≤ matchingPairExcess P T:=by
  have h:=matchingPairExcess_ge_sum_on P T hPT {q,r}
  rw [Finset.sum_pair hne] at h
  have hq6:=matchingPairComponentCard_ge_six_of_large P T q hq
  have hr6:=matchingPairComponentCard_ge_six_of_large P T r hr
  omega

end Finite
end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `matching_closed_component_fiber` -/

section

/-! Exact transport of a whole PT component through an actual closed
physical fiber. Every global path stays in the fiber by its two original
mate invariances. The inverse retains the literal original vertex. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber
variable {V C : Type*}

 theorem pairSetoid_le_invariant_kernel (P T : Wick.Pairing (id : V→ V))
    (f : V→ C) (hP : ∀v,f (P.val v)=f v) (hT : ∀v,f (T.val v)=f v) :
    pairSetoid P T≤ Setoid.ker f:=by
  apply sup_le
  · rintro x y (h|h)
    · exact congrArg f h
    · exact (congrArg f h).trans (hP y)
  · rintro x y (h|h)
    · exact congrArg f h
    · exact (congrArg f h).trans (hT y)

noncomputable def closedFiberPair_componentFiberEquiv (P T : Wick.Pairing (id : V→ V))
    (f : V→ C) (hP : ∀v,f (P.val v)=f v) (hT : ∀v,f (T.val v)=f v) (c : C)
    (z : {v : V //f v=c}) :
    {w : {v : V //f v=c} //
      Quotient.mk (pairSetoid (closedFiberMatching P f hP c) (closedFiberMatching T f hT c)) w=
        Quotient.mk (pairSetoid (closedFiberMatching P f hP c) (closedFiberMatching T f hT c)) z} ≃
    {w : V //Quotient.mk (pairSetoid P T) w=Quotient.mk (pairSetoid P T) z.val} where
  toFun w:=⟨w.val.val,by
    apply Quotient.sound
    have h:=Quotient.exact w.property
    have heq:=congrArg (fun r : Setoid {v : V //f v=c}=>r.r w.val z)
      (closedFiberPairSetoid_eq_comap P T f hP hT c)
    exact heq.mp h⟩
  invFun w:=by
    have hglobal : (pairSetoid P T).r w.val z.val:=Quotient.exact w.property
    have hf : f w.val=c:=((pairSetoid_le_invariant_kernel P T f hP hT) hglobal).trans z.property
    refine ⟨⟨w.val,hf⟩,?_⟩
    apply Quotient.sound
    rw [closedFiberPairSetoid_eq_comap]
    exact hglobal
  left_inv w:=by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv w:=by
    apply Subtype.ext
    rfl

 theorem matchingPairComponentCard_closedFiber_at [Fintype V]
    (P T : Wick.Pairing (id : V→ V)) (f : V→ C)
    (hP : ∀v,f (P.val v)=f v) (hT : ∀v,f (T.val v)=f v) (c : C)
    (z : {v : V //f v=c}) :
    matchingPairComponentCard (closedFiberMatching P f hP c) (closedFiberMatching T f hT c)
      (Quotient.mk _ z)=matchingPairComponentCard P T (Quotient.mk _ z.val):=
  Nat.card_congr (closedFiberPair_componentFiberEquiv P T f hP hT c z)

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `matching_closed_fiber_excess_sum` -/

section

/-! The exact additive PT excess over actual invariant function fibers.
The sigma quotient equivalence reconstructs every original component,
including empty fibers, without a coverage or component-count premise. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber
variable {V C : Type*} [Fintype V] [Fintype C]
noncomputable local instance fiberSumQuotientFintype {A : Type*} [Finite A]
    (r : Setoid A) : Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def invariantFiberQuotientEquiv (r : Setoid V) (f : V→ C)
    (hf : r≤ Setoid.ker f) :
    (Σc : C,Quotient (r.comap (Subtype.val : {v : V //f v=c}→ V)))≃Quotient r:=
  .trans (.symm <| .sigmaCongrRight fun c=>.subtypeQuotientEquivQuotientSubtype
    (s₁:=r) (s₂:=r.comap Subtype.val) (fun v=>f v=c)
    (fun q=>q.lift f (fun _ _ h=>hf h)=c) (fun _=>Iff.rfl) (fun _ _=>Iff.rfl))
    (.sigmaFiberEquiv (fun q : Quotient r=>q.lift f (fun _ _ h=>hf h)))

 theorem invariantFiber_card_sum (f : V→ C) :
    (∑c : C,Nat.card {v : V //f v=c})=Nat.card V:=by
  simpa only [Nat.card_sigma] using Nat.card_congr (Equiv.sigmaFiberEquiv f)

 theorem closedFiberPair_classes_sum (P T : Wick.Pairing (id : V→ V))
    (f : V→ C) (hP : ∀v,f (P.val v)=f v) (hT : ∀v,f (T.val v)=f v) :
    (∑c : C,Nat.card (Quotient (pairSetoid
      (closedFiberMatching P f hP c) (closedFiberMatching T f hT c))))=
      Nat.card (Quotient (pairSetoid P T)):=by
  have h (c : C) : Nat.card (Quotient (pairSetoid
      (closedFiberMatching P f hP c) (closedFiberMatching T f hT c)))=
      Nat.card (Quotient ((pairSetoid P T).comap (Subtype.val : {v : V //f v=c}→ V))):=by
    rw [closedFiberPairSetoid_eq_comap]
  calc
    _=∑c : C,Nat.card (Quotient ((pairSetoid P T).comap
        (Subtype.val : {v : V //f v=c}→ V))):=Finset.sum_congr rfl (fun c _=>h c)
    _=Nat.card (Quotient (pairSetoid P T)):=by
      simpa only [Nat.card_sigma] using Nat.card_congr
        (invariantFiberQuotientEquiv (pairSetoid P T) f
          (pairSetoid_le_invariant_kernel P T f hP hT))

 theorem closedFiberPair_excess_sum (P T : Wick.Pairing (id : V→ V))
    (f : V→ C) (hP : ∀v,f (P.val v)=f v) (hT : ∀v,f (T.val v)=f v) :
    (∑c : C,matchingPairExcess (closedFiberMatching P f hP c)
      (closedFiberMatching T f hT c))=matchingPairExcess P T:=by
  unfold matchingPairExcess
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [←Nat.cast_sum,invariantFiber_card_sum,←Nat.cast_sum,
    closedFiberPair_classes_sum P T f hP hT]

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `slot_row_mate_recovery` -/

section

/-! A literal two-slot physical row needs only one entering mate. Once
both actual matchings commute with the fixed angular involution at that
entry, its other mate is forced. No row ordering or recovery field is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
variable {V Y : Type*} [Fintype V]

 omit [Fintype V] in
 theorem twoSlotRow_eq_entry_or_angle (T : Wick.Pairing (id : V → V))
    (f : V → Y) (hT : ∀ z,f (T.val z)=f z) (z w : V)
    (hcard : Nat.card {v : V //f v=f z}=2) (hw : f w=f z) :
    w=z ∨ w=T.val z:=by
  let A:={v : V //f v=f z}
  let a0 : A:=⟨z,rfl⟩
  let aT : A:=⟨T.val z,hT z⟩
  let aw : A:=⟨w,hw⟩
  have ht : aT≠a0:=fun h => T.property.2 z (congrArg Subtype.val h)
  obtain ⟨a,ha,hu⟩:=(Nat.card_eq_two_iff' a0).mp hcard
  by_cases hw0 : aw=a0
  · exact Or.inl (congrArg Subtype.val hw0)
  · exact Or.inr (congrArg Subtype.val ((hu aw hw0).trans (hu aT ht).symm))

 omit [Fintype V] in
 theorem twoSlotRow_mate_recovery (P U T : Wick.Pairing (id : V → V))
    (f : V → Y) (hT : ∀ z,f (T.val z)=f z) (z : V)
    (hcard : Nat.card {v : V //f v=f z}=2)
    (hP : P.val (T.val z)=T.val (P.val z))
    (hU : U.val (T.val z)=T.val (U.val z)) (he : P.val z=U.val z)
    (w : V) (hw : f w=f z) : P.val w=U.val w:=by
  rcases twoSlotRow_eq_entry_or_angle T f hT z w hcard hw with rfl|rfl
  · exact he
  · exact hP.trans ((congrArg T.val he).trans hU.symm)

 theorem twoSlotRow_normal_mate_recovery (P U T : Wick.Pairing (id : V → V))
    (hPT : ∀ z,P.val z≠T.val z) (hUT : ∀ z,U.val z≠T.val z)
    (f : V → Y) (hT : ∀ z,f (T.val z)=f z) (z : V)
    (hcard : Nat.card {v : V //f v=f z}=2)
    (hP : z∉largePairSlots P T) (hU : z∉largePairSlots U T)
    (he : P.val z=U.val z) (w : V) (hw : f w=f z) : P.val w=U.val w:=
  twoSlotRow_mate_recovery P U T f hT z hcard
    (pairMatchings_commute_of_not_mem_largePairSlots P T hPT z hP)
    (pairMatchings_commute_of_not_mem_largePairSlots U T hUT z hU) he w hw

end EllipsoidFitting.Graph.MatchingEdges

end
