import graph.two.port_anchored_network_suppression
import graph.two.slot_row_mate_recovery
import graph.finite.quotient.boundary_merge
import graph.alternating.matching_sharp_profile_count

/-!
# Matching

This module collects the following parts, each in its own section:

- `matching_component_exploration`: Actual cubic root-port exploration with local closure addresses
- `matching_component_recovery`: A cubic component is recovered with its final pair forced
- `matching_component_profile`: Exact discovery and local closure profile of the actual cubic walk
- `matching_global_recovery`: Canonical recovery of a whole cubic original matching
- `matching_global_profile`: Genuine component sizes and counts in the canonical cubic code
-/

/-! ## `matching_component_exploration` -/

section

/-! # Actual cubic root-port exploration with local closure addresses

The next original port depends only on the current discovered rows and
known original mate domain. Discovery records a global physical-row
address; a closure records only the rank of its receiver among already
discovered rows. Equal event words recover every read original mate and
both computed states. There is no independently supplied spanning tree.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.CubicExploration
open MatchingFiber FiniteIncidence
variable {R : Type*} [Fintype R]
abbrev Port (R : Type*):=R×Fin 3
abbrev Pairing (R : Type*):=Wick.Pairing (id : Port R→ Port R)

omit [Fintype R] in
noncomputable def rowRank (A : Finset R) (r : R) (hr : r∈A) : ℕ:=
  ((Fintype.equivFin A) ⟨r,hr⟩).val

 omit [Fintype R] in
 theorem rowRank_lt (A : Finset R) (r : R) (hr : r∈A) : rowRank A r hr< A.card:=by
  have h:=((Fintype.equivFin A) ⟨r,hr⟩).isLt
  simpa only [rowRank,Fintype.card_coe] using h

 omit [Fintype R] in
 theorem rowRank_injective (A : Finset R) (r s : R) (hr : r∈A) (hs : s∈A)
    (he : rowRank A r hr=rowRank A s hs) : r=s:=
  congrArg Subtype.val ((Fintype.equivFin A).injective (Fin.ext he))

inductive Event (R : Type*) where
  | discover (receiver : R) (port : Fin 3)
  | close (receiverRank : ℕ) (port : Fin 3)
  deriving DecidableEq

noncomputable def event (P : Pairing R) (A : Finset R) (x : Port R) : Event R:=
  if hr : (P.val x).1∈A then Event.close (rowRank A (P.val x).1 hr) (P.val x).2
  else Event.discover (P.val x).1 (P.val x).2

 omit [Fintype R] in
 theorem event_recovers_mate (P G : Pairing R) (A : Finset R) (x : Port R)
    (he : event P A x=event G A x) : P.val x=G.val x:=by
  by_cases hP : (P.val x).1∈A <;> by_cases hG : (G.val x).1∈A
  · have hh : Event.close (R:=R) (rowRank A (P.val x).1 hP) (P.val x).2=
        Event.close (rowRank A (G.val x).1 hG) (G.val x).2:=by
      simpa only [event,dite_eq_left hP,dite_eq_left hG] using he
    have hh:=Event.close.inj hh
    exact Prod.ext (rowRank_injective A _ _ hP hG hh.1) hh.2
  · simp only [event,dite_eq_left hP,dite_eq_right hG] at he
    cases he
  · simp only [event,dite_eq_right hP,dite_eq_left hG] at he
    cases he
  · have hh : Event.discover (P.val x).1 (P.val x).2=Event.discover (G.val x).1 (G.val x).2:=by
      simpa only [event,dite_eq_right hP,dite_eq_right hG] using he
    exact Prod.ext (Event.discover.inj hh).1 (Event.discover.inj hh).2

noncomputable def frontier (A : Finset R) (K : Finset (Port R)) : Option (Port R):=
  if h : ∃x : Port R,x.1∈A ∧ x∉K then some (Classical.choose h) else none

 theorem frontier_spec (A : Finset R) (K : Finset (Port R)) (x : Port R)
    (he : frontier A K=some x) : x.1∈A ∧ x∉K:=by
  unfold frontier at he
  split_ifs at he with h
  · have hx : Classical.choose h=x:=Option.some.inj he
    exact hx ▸ Classical.choose_spec h

noncomputable def updateRows (P : Pairing R) (A : Finset R) (x : Port R) : Finset R:=insert (P.val x).1 A
noncomputable def updateKnown (P : Pairing R) (K : Finset (Port R)) (x : Port R) : Finset (Port R):=
  insert x (insert (P.val x) K)

omit [Fintype R] in
def MateClosed (P : Pairing R) (K : Finset (Port R)) : Prop:=∀x∈K,P.val x∈K

 omit [Fintype R] in
 theorem updateKnown_closed (P : Pairing R) (K : Finset (Port R)) (hK : MateClosed P K) (x : Port R) :
    MateClosed P (updateKnown P K x):=by
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · rcases Finset.mem_insert.mp hz with rfl|hz
    · rw [P.property.1]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hK z hz))

 omit [Fintype R] in
 theorem updateKnown_card (P : Pairing R) (K : Finset (Port R)) (hK : MateClosed P K)
    (x : Port R) (hx : x∉K) : (updateKnown P K x).card=K.card+2:=by
  have hp : P.val x∉K:=by
    intro hp
    have h:=hK (P.val x) hp
    exact hx (by simpa only [P.property.1] using h)
  rw [updateKnown,Finset.card_insert_of_notMem (by
    intro h
    rcases Finset.mem_insert.mp h with h|h
    · exact P.property.2 x h.symm
    · exact hx h),Finset.card_insert_of_notMem hp]

noncomputable def run : ℕ→ Pairing R→ Finset R→ Finset (Port R)→
    Finset R×(Finset (Port R)×List (Event R))
  | 0,_,A,K=>(A,K,[])
  | fuel+1,P,A,K=>match frontier A K with
    | none=>(A,K,[])
    | some x=>let Z:=run fuel P (updateRows P A x) (updateKnown P K x)
      (Z.1,Z.2.1,event P A x::Z.2.2)

 theorem run_contains (fuel : ℕ) (P : Pairing R) (A : Finset R) (K : Finset (Port R)) :
    A⊆(run fuel P A K).1 ∧ K⊆(run fuel P A K).2.1:=by
  induction fuel generalizing A K with
  | zero=>exact ⟨Finset.Subset.refl _,Finset.Subset.refl _⟩
  | succ fuel ih=>
    cases he : frontier A K with
    | none=>simpa only [run,he] using (show A⊆A ∧ K⊆K from ⟨Finset.Subset.refl _,Finset.Subset.refl _⟩)
    | some x=>
      have hi:=ih (updateRows P A x) (updateKnown P K x)
      simpa only [run,he] using (show A⊆(run fuel P (updateRows P A x) (updateKnown P K x)).1 ∧
          K⊆(run fuel P (updateRows P A x) (updateKnown P K x)).2.1 from
        ⟨(Finset.subset_insert _ _).trans hi.1,
          (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)).trans hi.2⟩)

 theorem run_closed (fuel : ℕ) (P : Pairing R) (A : Finset R) (K : Finset (Port R))
    (hK : MateClosed P K) : MateClosed P (run fuel P A K).2.1:=by
  induction fuel generalizing A K with
  | zero=>exact hK
  | succ fuel ih=>
    cases he : frontier A K with
    | none=>simpa only [run,he] using hK
    | some x=>simpa only [run,he] using ih (updateRows P A x) (updateKnown P K x) (updateKnown_closed P K hK x)

 theorem run_recovery (fuel : ℕ) (P G : Pairing R) (A : Finset R) (K : Finset (Port R))
    (hknown : ∀x∈K,P.val x=G.val x)
    (hword : (run fuel P A K).2.2=(run fuel G A K).2.2) :
    (run fuel P A K).1=(run fuel G A K).1 ∧ (run fuel P A K).2.1=(run fuel G A K).2.1 ∧
      ∀x∈(run fuel P A K).2.1,P.val x=G.val x:=by
  induction fuel generalizing A K with
  | zero=>exact ⟨rfl,rfl,hknown⟩
  | succ fuel ih=>
    cases he : frontier A K with
    | none=>simpa only [run,he] using (show A=A ∧ K=K ∧ (∀x∈K,P.val x=G.val x) from ⟨rfl,rfl,hknown⟩)
    | some x=>
      have hw:=hword
      simp only [run,he,List.cons.injEq] at hw
      have hm:=event_recovers_mate P G A x hw.1
      have hA : updateRows P A x=updateRows G A x:=congrArg (fun y=>insert y.1 A) hm
      have hK : updateKnown P K x=updateKnown G K x:=congrArg (fun y=>insert x (insert y K)) hm
      have hknown' : ∀y∈updateKnown P K x,P.val y=G.val y:=by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact hm
        · rcases Finset.mem_insert.mp hy with rfl|hy
          · exact (P.property.1 x).trans
              ((congrArg G.val hm).trans (G.property.1 x)).symm
          · exact hknown y hy
      have hword' : (run fuel P (updateRows P A x) (updateKnown P K x)).2.2=
          (run fuel G (updateRows P A x) (updateKnown P K x)).2.2:=by
        simpa only [hA,hK] using hw.2
      have hi:=ih (updateRows P A x) (updateKnown P K x) hknown' hword'
      simpa only [run,he,hA,hK] using hi

end EllipsoidFitting.Graph.MatchingEdges.CubicExploration

end

/-! ## `matching_component_recovery` -/

section

/-! # A cubic component is recovered with its final pair forced

Actual mate-generated row connectivity supplies every frontier. Reading
3m/2-1 edges in a true m-row component leaves exactly two original ports,
whose mate is forced. No contour or discovery-tree premise is supplied.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.CubicExploration
open MatchingFiber FiniteIncidence
variable {R : Type*} [Fintype R]

noncomputable def support (P : Pairing R) (r : R) : Finset R:=
  quotientPhysicalSupport (imageSetoid P Prod.fst) (Quotient.mk _ r)

omit [Fintype R] in
structure Invariant (P : Pairing R) (r : R) (A : Finset R) (K : Finset (Port R)) : Prop where
  root : r∈A
  rows : A⊆support P r
  known : K⊆A.product Finset.univ
  closed : MateClosed P K

 theorem invariant_start (P : Pairing R) (r : R) : Invariant P r {r} ∅:=by
  refine ⟨Finset.mem_singleton_self _,?_,Finset.empty_subset _,?_⟩
  · intro a ha
    have he:=Finset.mem_singleton.mp ha
    subst a
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  · intro x hx
    cases hx

 theorem invariant_step (P : Pairing R) (r : R) (A : Finset R) (K : Finset (Port R))
    (hi : Invariant P r A K) (x : Port R) (hx : x.1∈A) :
    Invariant P r (updateRows P A x) (updateKnown P K x):=by
  have htarget : (P.val x).1∈support P r:=by
    have hs:=(Finset.mem_filter.mp (hi.rows hx)).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    exact (Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge x))).trans hs
  refine ⟨Finset.mem_insert_of_mem hi.root,?_,?_,updateKnown_closed P K hi.closed x⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact htarget
    · exact hi.rows ha
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem hx,Finset.mem_univ _⟩
    · rcases Finset.mem_insert.mp hz with rfl|hz
      · exact Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _,Finset.mem_univ _⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_product.mp (hi.known hz)).1,Finset.mem_univ _⟩

 theorem frontier_none_iff (A : Finset R) (K : Finset (Port R)) :
    frontier A K=none ↔ ∀x : Port R,x.1∈A→ x∈K:=by
  constructor
  · intro he x hx
    by_contra hn
    have hh : ∃y : Port R,y.1∈A ∧ y∉K:=⟨x,hx,hn⟩
    simp only [frontier,dite_eq_left hh] at he
    cases he
  · intro h
    have hn : ¬∃x : Port R,x.1∈A ∧ x∉K:=fun ⟨x,hx,hn⟩=> hn (h x hx)
    simp only [frontier,dite_eq_right hn]

 theorem terminal_state_exact (P : Pairing R) (r : R) (A : Finset R) (K : Finset (Port R))
    (hi : Invariant P r A K) (hn : frontier A K=none) :
    A=support P r ∧ K=(support P r).product Finset.univ:=by
  have hall:=(frontier_none_iff A K).mp hn
  have hm (x : Port R) : (P.val x).1∈A ↔ x.1∈A:=by
    constructor
    · intro hp
      have hk:=hi.closed (P.val x) (hall (P.val x) hp)
      have hk' : x∈K:=by simpa only [P.property.1] using hk
      exact (Finset.mem_product.mp (hi.known hk')).1
    · intro hx
      exact (Finset.mem_product.mp (hi.known (hi.closed x (hall x hx)))).1
  have hs : imageSetoid P Prod.fst≤ Setoid.ker (fun a : R=> a∈A):=by
    apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge x=> exact propext (hm x)
  have he : A=support P r:=by
    apply Finset.Subset.antisymm hi.rows
    intro a ha
    have hh:=hs (Quotient.exact (Finset.mem_filter.mp ha).2)
    change (a∈A)=(r∈A) at hh
    exact hh.mpr hi.root
  refine ⟨he,Finset.Subset.antisymm ?_ ?_⟩
  · simpa only [he] using hi.known
  · intro x hx
    exact hall x (by simpa only [he] using (Finset.mem_product.mp hx).1)

 theorem frontier_exists_of_not_full (P : Pairing R) (r : R) (A : Finset R) (K : Finset (Port R))
    (hi : Invariant P r A K) (hcard : K.card<3*(support P r).card) :
    ∃x : Port R,frontier A K=some x:=by
  cases he : frontier A K with
  | some x=> exact ⟨x,rfl⟩
  | none=>
    have hk:=(terminal_state_exact P r A K hi he).2
    have hc : K.card=(support P r).card*3:=by
      simpa only [Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin] using congrArg Finset.card hk
    omega

 theorem run_full_statistics (fuel : ℕ) (P : Pairing R) (r : R) (A : Finset R) (K : Finset (Port R))
    (hi : Invariant P r A K) (hcap : K.card+2*fuel<3*(support P r).card) :
    Invariant P r (run fuel P A K).1 (run fuel P A K).2.1 ∧
      (run fuel P A K).2.1.card=K.card+2*fuel ∧ (run fuel P A K).2.2.length=fuel:=by
  induction fuel generalizing A K with
  | zero=> exact ⟨hi,by simp only [run,Nat.mul_zero,Nat.add_zero],rfl⟩
  | succ fuel ih=>
    obtain ⟨x,he⟩:=frontier_exists_of_not_full P r A K hi (by omega)
    have hx:=frontier_spec A K x he
    have hstep:=invariant_step P r A K hi x hx.1
    have hcard:=updateKnown_card P K hi.closed x hx.2
    have hz:=ih (updateRows P A x) (updateKnown P K x) hstep (by omega)
    simpa only [run,he,List.length_cons,hcard] using
      (show Invariant P r (run fuel P (updateRows P A x) (updateKnown P K x)).1
          (run fuel P (updateRows P A x) (updateKnown P K x)).2.1 ∧
        (run fuel P (updateRows P A x) (updateKnown P K x)).2.1.card=K.card+2*(fuel+1) ∧
        (run fuel P (updateRows P A x) (updateKnown P K x)).2.2.length+1=fuel+1 from
        ⟨hz.1,by omega,by omega⟩)

 theorem almost_full_rows_exact (P : Pairing R) (r : R) (A : Finset R) (K : Finset (Port R))
    (hi : Invariant P r A K) (hcard : K.card+2=3*(support P r).card) : A=support P r:=by
  apply Finset.eq_of_subset_of_card_le hi.rows
  have hle : K.card≤ A.card*3:=by
    simpa only [Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin] using Finset.card_le_card hi.known
  omega

 omit [Fintype R] in
 theorem remaining_two_mates_unique (P G : Pairing R) (U : Finset (Port R))
    (hcard : U.card=2) (hP : MateClosed P U) (hG : MateClosed G U) (x : Port R) (hx : x∈U) :
    P.val x=G.val x:=by
  obtain ⟨a,b,hab,hU⟩:=Finset.card_eq_two.mp hcard
  have hp:=hP x hx
  have hg:=hG x hx
  rw [hU] at hx hp hg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hp hg
  rcases hx with hx|hx
  · have hpa : P.val x=b:=hp.resolve_left (fun h=>P.property.2 x (h.trans hx.symm))
    have hga : G.val x=b:=hg.resolve_left (fun h=>G.property.2 x (h.trans hx.symm))
    exact hpa.trans hga.symm
  · have hpb : P.val x=a:=hp.resolve_right (fun h=>P.property.2 x (h.trans hx.symm))
    have hgb : G.val x=a:=hg.resolve_right (fun h=>G.property.2 x (h.trans hx.symm))
    exact hpb.trans hgb.symm

private noncomputable def slotClassEquiv (P : Pairing R) (r : R) :
    {z : Port R //Quotient.mk (imageSetoid P Prod.fst) z.1=Quotient.mk _ r}≃(support P r×Fin 3) where
  toFun z:=(⟨z.val.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.property⟩⟩,z.val.2)
  invFun z:=⟨(z.1.val,z.2),(Finset.mem_filter.mp z.1.property).2⟩
  left_inv z:=by apply Subtype.ext;rfl
  right_inv z:=by
    apply Prod.ext
    · apply Subtype.ext;rfl
    · rfl

 theorem support_card_pos (P : Pairing R) (r : R) : 0<(support P r).card:=
  Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

 theorem support_card_even (P : Pairing R) (r : R) : Even (support P r).card:=by
  let L : Port R→ Quotient (imageSetoid P Prod.fst):=fun z=> Quotient.mk _ z.1
  have hL (z : Port R) : L (P.val z)=L z:=
    Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge z))
  let PC:=closedFiberMatching P L hL (Quotient.mk _ r)
  have hp:=twice_edge_card PC
  have hc : Nat.card {z : Port R //Quotient.mk (imageSetoid P Prod.fst) z.1=Quotient.mk _ r}=
      3*(support P r).card:=by
    rw [Nat.card_congr (slotClassEquiv P r),Nat.card_prod,Nat.card_fin,
      Nat.card_eq_fintype_card,Fintype.card_coe]
    omega
  change 2*Nat.card (Edge PC)=Nat.card {z : Port R //Quotient.mk (imageSetoid P Prod.fst) z.1=Quotient.mk _ r} at hp
  rw [hc] at hp
  exact ⟨(support P r).card/2,by omega⟩

/-- The genuine m-row component needs only 3m/2-1 recorded original edges. -/
 theorem component_record_recovers (P G : Pairing R) (r : R) (m : ℕ)
    (hP : (support P r).card=m) (hG : (support G r).card=m)
    (hword : (run (3*m/2-1) P {r} ∅).2.2=(run (3*m/2-1) G {r} ∅).2.2)
    (x : Port R) (hx : x.1∈support P r) : P.val x=G.val x:=by
  have hm : Even m:=hP ▸ support_card_even P r
  have hpos : 0< m:=hP ▸ support_card_pos P r
  obtain ⟨d,hd⟩:=hm
  have harith : 2*(3*m/2-1)+2=3*m:=by omega
  have hsP:=run_full_statistics (3*m/2-1) P r {r} ∅ (invariant_start P r) (by simp only [Finset.card_empty,hP];omega)
  have hsG:=run_full_statistics (3*m/2-1) G r {r} ∅ (invariant_start G r) (by simp only [Finset.card_empty,hG];omega)
  let AP:=(run (3*m/2-1) P {r} ∅).1
  let KP:=(run (3*m/2-1) P {r} ∅).2.1
  let AG:=(run (3*m/2-1) G {r} ∅).1
  let KG:=(run (3*m/2-1) G {r} ∅).2.1
  have hcP : KP.card+2=3*(support P r).card:=by change _+2=3*(support P r).card;rw [hsP.2.1,hP];simpa only [Finset.card_empty,Nat.zero_add] using harith
  have hcG : KG.card+2=3*(support G r).card:=by change _+2=3*(support G r).card;rw [hsG.2.1,hG];simpa only [Finset.card_empty,Nat.zero_add] using harith
  have hAP : AP=support P r:=almost_full_rows_exact P r AP KP hsP.1 hcP
  have hAG : AG=support G r:=almost_full_rows_exact G r AG KG hsG.1 hcG
  have he:=run_recovery (3*m/2-1) P G {r} ∅ (by intro z hz;cases hz) hword
  have hsupport : support P r=support G r:=hAP.symm.trans (he.1.trans hAG)
  by_cases hknown : x∈KP
  · exact he.2.2 x hknown
  let U:=((support P r).product (Finset.univ : Finset (Fin 3)))\KP
  have hU : U.card=2:=by
    have hsub : KP⊆(support P r).product Finset.univ:=by
      have hh : KP⊆AP.product Finset.univ:=hsP.1.known
      rw [hAP] at hh
      exact hh
    have hh : ((support P r).product (Finset.univ : Finset (Fin 3))\KP).card=(support P r).card*3-KP.card:=by
      simpa only [Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin] using Finset.card_sdiff_of_subset hsub
    change ((support P r).product (Finset.univ : Finset (Fin 3))\KP).card=2
    rw [hh]
    omega
  have hclosed (M : Pairing R) (hset : support M r=support P r) (hK : MateClosed M KP) : MateClosed M U:=by
    intro z hz
    obtain ⟨hzC,hzn⟩:=Finset.mem_sdiff.mp hz
    have hzR:=(Finset.mem_product.mp hzC).1
    have hmR : (M.val z).1∈support P r:=by
      have hzR' : z.1∈support M r:=by simpa only [hset] using hzR
      have hh:=(Finset.mem_filter.mp hzR').2
      have heq : Quotient.mk (imageSetoid M Prod.fst) (M.val z).1=Quotient.mk _ z.1:=
        Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge z))
      have hr := heq.trans hh
      have hmem : (M.val z).1∈support M r:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩
      simpa only [hset] using hmem
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_product.mpr ⟨hmR,Finset.mem_univ _⟩,?_⟩
    intro hmK
    have hzK:=hK (M.val z) hmK
    exact hzn (by simpa only [M.property.1] using hzK)
  have hKP : MateClosed P KP:=hsP.1.closed
  have heK : KP=KG:=he.2.1
  have hKG : MateClosed G KP:=by rw [heK];exact hsG.1.closed
  exact remaining_two_mates_unique P G U hU (hclosed P rfl hKP) (hclosed G hsupport.symm hKG) x
    (Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,hknown⟩)

end EllipsoidFitting.Graph.MatchingEdges.CubicExploration

end

/-! ## `matching_component_profile` -/

section

/-! # Exact discovery and local closure profile of the actual cubic walk

The m-row component record has m-1 global discoveries and m/2 local
closures. Every local receiver rank is below m. These facts follow from
the computed states and actual component cardinality; they are not record
budget assumptions.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.CubicExploration
variable {R : Type*} [Fintype R]

def discoveries : List (Event R)→ℕ
  | []=>0
  | Event.discover _ _::L=> discoveries L+1
  | Event.close _ _::L=> discoveries L

omit [Fintype R] in
def closures : List (Event R)→ℕ
  | []=>0
  | Event.discover _ _::L=> closures L
  | Event.close _ _::L=> closures L+1

 omit [Fintype R] in
 theorem event_counts_add (L : List (Event R)) : discoveries L+closures L=L.length:=by
  induction L with
  | nil=> rfl
  | cons e L ih=> cases e <;> simp only [discoveries,closures,List.length_cons] <;> omega

 theorem run_discovered_rows (fuel : ℕ) (P : Pairing R) (A : Finset R) (K : Finset (Port R)) :
    (run fuel P A K).1.card=A.card+discoveries (run fuel P A K).2.2:=by
  induction fuel generalizing A K with
  | zero=> simp only [run,discoveries,Nat.add_zero]
  | succ fuel ih=>
    cases he : frontier A K with
    | none=> simp only [run,he,discoveries,Nat.add_zero]
    | some x=>
      have hi:=ih (updateRows P A x) (updateKnown P K x)
      by_cases hm : (P.val x).1∈A
      · have hA : (updateRows P A x).card=A.card:=Finset.card_insert_of_mem hm
        simp only [run,he,event,dite_eq_left hm,discoveries]
        simpa only [hA] using hi
      · have hA : (updateRows P A x).card=A.card+1:=Finset.card_insert_of_notMem hm
        simp only [run,he,event,dite_eq_right hm,discoveries]
        omega

 theorem run_closure_rank_lt (fuel : ℕ) (P : Pairing R) (r : R) (A : Finset R) (K : Finset (Port R))
    (hi : Invariant P r A K) (j : ℕ) (u : Fin 3)
    (hmem : Event.close j u∈(run fuel P A K).2.2) : j<(support P r).card:=by
  induction fuel generalizing A K with
  | zero=> cases hmem
  | succ fuel ih=>
    cases he : frontier A K with
    | none=> simp only [run,he,List.not_mem_nil] at hmem
    | some x=>
      simp only [run,he,List.mem_cons] at hmem
      rcases hmem with hhead|htail
      · by_cases hm : (P.val x).1∈A
        · have heq : Event.close (R:=R) j u=Event.close (rowRank A (P.val x).1 hm) (P.val x).2:=by
            simpa only [event,dite_eq_left hm] using hhead
          have hj:=(Event.close.inj heq).1
          have hr:=rowRank_lt A (P.val x).1 hm
          have hcard:=Finset.card_le_card hi.rows
          omega
        · simp only [event,dite_eq_right hm] at hhead
          cases hhead
      · exact ih (updateRows P A x) (updateKnown P K x)
          (invariant_step P r A K hi x (frontier_spec A K x he).1) htail

 theorem actual_component_profile (P : Pairing R) (r : R) (m : ℕ) (hm : (support P r).card=m) :
    discoveries (run (3*m/2-1) P {r} ∅).2.2=m-1 ∧
    closures (run (3*m/2-1) P {r} ∅).2.2=m/2 ∧
    (∀j u,Event.close j u∈(run (3*m/2-1) P {r} ∅).2.2→ j< m):=by
  have hEven : Even m:=hm ▸ support_card_even P r
  have hpos : 0< m:=hm ▸ support_card_pos P r
  obtain ⟨d,hd⟩:=hEven
  have harith : 2*(3*m/2-1)+2=3*m:=by omega
  have hs:=run_full_statistics (3*m/2-1) P r {r} ∅ (invariant_start P r)
    (by simp only [Finset.card_empty,hm];omega)
  have hrows : (run (3*m/2-1) P {r} ∅).1=support P r:=by
    apply almost_full_rows_exact P r _ _ hs.1
    rw [hs.2.1,hm]
    simpa only [Finset.card_empty,Nat.zero_add] using harith
  have hD:=run_discovered_rows (3*m/2-1) P {r} ∅
  have hC:=event_counts_add (run (3*m/2-1) P {r} ∅).2.2
  simp only [hrows,hm,Finset.card_singleton,hs.2.2] at hD hC
  refine ⟨by omega,by omega,?_⟩
  intro j u hj
  simpa only [hm] using run_closure_rank_lt (3*m/2-1) P r {r} ∅ (invariant_start P r) j u hj

end EllipsoidFitting.Graph.MatchingEdges.CubicExploration

end

/-! ## `matching_global_recovery` -/

section

/-! # Canonical recovery of a whole cubic original matching

The next component root is computed from the rows already visited. Each
packet records the actual component size and its original exploration
word. The final pair in each component remains forced. No permutation of
components or additional receiver roots occurs in this code.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.CubicExploration
open MatchingFiber FiniteIncidence
variable {R : Type*} [Fintype R]

noncomputable def nextRoot (U : Finset R) : Option R:=
  if h : ∃r : R,r∉U then some (Classical.choose h) else none

 theorem nextRoot_spec (U : Finset R) (r : R) (he : nextRoot U=some r) : r∉U:=by
  unfold nextRoot at he
  split_ifs at he with h
  have hr : Classical.choose h=r:=Option.some.inj he
  exact hr ▸ Classical.choose_spec h

 theorem nextRoot_none (U : Finset R) (he : nextRoot U=none) : U=Finset.univ:=by
  apply Finset.eq_univ_of_forall
  intro r
  by_contra hr
  have h : ∃a : R,a∉U:=⟨r,hr⟩
  simp only [nextRoot,dite_eq_left h] at he
  cases he

structure ComponentPacket (R : Type*) where
  size : ℕ
  word : List (Event R)
  deriving DecidableEq

noncomputable def componentPacket (P : Pairing R) (r : R) : ComponentPacket R:=
  ⟨(support P r).card,(run (3*(support P r).card/2-1) P {r} ∅).2.2⟩

 theorem component_packet_support_eq (P G : Pairing R) (r : R)
    (he : componentPacket P r=componentPacket G r) : support P r=support G r:=by
  have hcard : (support P r).card=(support G r).card:=congrArg ComponentPacket.size he
  let m:=(support P r).card
  have hm : Even m:=support_card_even P r
  have hpos : 0< m:=support_card_pos P r
  obtain ⟨d,hd⟩:=hm
  have harith : 2*(3*m/2-1)+2=3*m:=by omega
  have hP : (support P r).card=m:=rfl
  have hG : (support G r).card=m:=hcard.symm
  have hsP:=run_full_statistics (3*m/2-1) P r {r} ∅ (invariant_start P r)
    (by simp only [Finset.card_empty,hP];omega)
  have hsG:=run_full_statistics (3*m/2-1) G r {r} ∅ (invariant_start G r)
    (by simp only [Finset.card_empty,hG];omega)
  have hAP : (run (3*m/2-1) P {r} ∅).1=support P r:=
    almost_full_rows_exact P r _ _ hsP.1 (by rw [hsP.2.1,hP];simpa only [Finset.card_empty,Nat.zero_add] using harith)
  have hAG : (run (3*m/2-1) G {r} ∅).1=support G r:=
    almost_full_rows_exact G r _ _ hsG.1 (by rw [hsG.2.1,hG];simpa only [Finset.card_empty,Nat.zero_add] using harith)
  have hword : (run (3*m/2-1) P {r} ∅).2.2=(run (3*m/2-1) G {r} ∅).2.2:=by
    have hw:=congrArg ComponentPacket.word he
    simpa only [componentPacket,hP,hG] using hw
  have hr:=run_recovery (3*m/2-1) P G {r} ∅ (by intro x hx;cases hx) hword
  exact hAP.symm.trans (hr.1.trans hAG)

 theorem component_packet_recovers (P G : Pairing R) (r : R)
    (he : componentPacket P r=componentPacket G r) (x : Port R) (hx : x.1∈support P r) :
    P.val x=G.val x:=by
  have hcard : (support P r).card=(support G r).card:=congrArg ComponentPacket.size he
  apply component_record_recovers P G r (support P r).card rfl hcard.symm
  · have hw:=congrArg ComponentPacket.word he
    simpa only [componentPacket,hcard] using hw
  · exact hx

noncomputable def componentRun : ℕ→ Pairing R→ Finset R→ List (ComponentPacket R)
  | 0,_,_=>[]
  | fuel+1,P,U=> match nextRoot U with
    | none=>[]
    | some r=> componentPacket P r::componentRun fuel P (U∪support P r)

 theorem component_union_progress (P : Pairing R) (U : Finset R) (r : R) (hr : r∉U) :
    U.card<(U∪support P r).card:=by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,?_⟩
  intro he
  have hm : r∈U∪support P r:=Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
  exact hr (he.symm ▸ hm)

/-- Equal canonical packet words recover the entire original matching. -/
 theorem componentRun_recovers (fuel : ℕ) (P G : Pairing R) (U : Finset R)
    (hcap : Fintype.card R-U.card≤ fuel)
    (hknown : ∀x : Port R,x.1∈U→ P.val x=G.val x)
    (he : componentRun fuel P U=componentRun fuel G U) : P=G:=by
  induction fuel generalizing U with
  | zero=>
    have hcard : U.card=Fintype.card R:=by
      have hu:=Finset.card_le_univ U
      omega
    have hU : U=Finset.univ:=Finset.eq_univ_of_card U hcard
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact hknown x (by rw [hU];exact Finset.mem_univ _)
  | succ fuel ih=>
    cases hr : nextRoot U with
    | none=>
      have hU:=nextRoot_none U hr
      apply Subtype.ext
      apply Equiv.ext
      intro x
      exact hknown x (by rw [hU];exact Finset.mem_univ _)
    | some r=>
      have hword:=he
      simp only [componentRun,hr,List.cons.injEq] at hword
      have hs:=component_packet_support_eq P G r hword.1
      have hprogress:=component_union_progress P U r (nextRoot_spec U r hr)
      have hcap' : Fintype.card R-(U∪support P r).card≤ fuel:=by omega
      apply ih (U∪support P r) hcap'
      · intro x hx
        rcases Finset.mem_union.mp hx with hx|hx
        · exact hknown x hx
        · exact component_packet_recovers P G r hword.1 x hx
      · simpa only [hs] using hword.2

noncomputable def globalRecord (P : Pairing R) : List (ComponentPacket R):=
  componentRun (Fintype.card R) P ∅

 theorem globalRecord_injective : Function.Injective (globalRecord (R:=R)):=by
  intro P G he
  exact componentRun_recovers (Fintype.card R) P G ∅ (by simp)
    (by intro x hx;cases hx) he

end EllipsoidFitting.Graph.MatchingEdges.CubicExploration

end

/-! ## `matching_global_profile` -/

section

/-! # Genuine component sizes and counts in the canonical cubic code

Whole-class deletion removes each actual mate-generated row class once.
Thus packet sizes sum to the original number of rows and packet count is
exactly the actual quotient cardinality. Every local queue has the sharp
discovery/closure profile derived from the original exploration.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.CubicExploration
open MatchingFiber FiniteIncidence
open AlternatingSlots.Canonical.WholeComponent
variable {R : Type*} [Fintype R]
noncomputable local instance (s : Setoid R) : Fintype (Quotient s):=Fintype.ofFinite _

noncomputable def componentRootRun : ℕ→ Pairing R→ Finset R→ List R
  | 0,_,_=>[]
  | fuel+1,P,U=> match nextRoot U with
    | none=>[]
    | some r=> r::componentRootRun fuel P (U∪support P r)

 theorem componentRun_eq_roots (fuel : ℕ) (P : Pairing R) (U : Finset R) :
    componentRun fuel P U=(componentRootRun fuel P U).map (componentPacket P):=by
  induction fuel generalizing U with
  | zero=> rfl
  | succ fuel ih=>
    cases hr : nextRoot U with
    | none=> simp only [componentRun,componentRootRun,hr,List.map_nil]
    | some r=> simp only [componentRun,componentRootRun,hr,List.map_cons,ih]

private theorem missingCost_univ (s : Setoid R) (w : Quotient s→ℕ) :
    missingCost s id w (Finset.univ : Finset R)=0:=by
  simp [missingCost,missingClasses]

 theorem componentRootRun_weight_sum (fuel : ℕ) (P : Pairing R) (U : Finset R)
    (hcap : Fintype.card R-U.card≤ fuel) (w : Quotient (imageSetoid P Prod.fst)→ℕ) :
    ((componentRootRun fuel P U).map (fun r=> w (Quotient.mk _ r))).sum=
      missingCost (imageSetoid P Prod.fst) id w U:=by
  induction fuel generalizing U with
  | zero=>
    have hcard : U.card=Fintype.card R:=by have hh:=Finset.card_le_univ U;omega
    have hU : U=Finset.univ:=Finset.eq_univ_of_card U hcard
    simp only [componentRootRun,List.map_nil,List.sum_nil,hU,missingCost_univ]
  | succ fuel ih=>
    cases hr : nextRoot U with
    | none=>
      have hU:=nextRoot_none U hr
      rw [componentRootRun,hr]
      simp only [List.map_nil,List.sum_nil,hU,missingCost_univ]
    | some r=>
      have hn:=nextRoot_spec U r hr
      have hprog:=component_union_progress P U r hn
      have hcap' : Fintype.card R-(U∪support P r).card≤ fuel:=by omega
      have hC : Quotient.mk (imageSetoid P Prod.fst) r∈missingClasses (imageSetoid P Prod.fst) id U:=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨r,hn,rfl⟩⟩
      have hdrop:=missingCost_class_update (imageSetoid P Prod.fst) id w U (Quotient.mk _ r) hC
      change w (Quotient.mk _ r)+missingCost (imageSetoid P Prod.fst) id w (U∪support P r)=
        missingCost (imageSetoid P Prod.fst) id w U at hdrop
      simpa only [componentRootRun,hr,List.map_cons,List.sum_cons,ih _ hcap'] using hdrop

private theorem missingClasses_empty (s : Setoid R) :
    missingClasses s id (∅ : Finset R)=Finset.univ:=by
  apply Finset.eq_univ_of_forall
  intro C
  obtain ⟨r,hr⟩:=Quotient.exists_rep C
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨r,by simp,hr⟩⟩

omit [Fintype R] in
private theorem sum_map_ones (L : List R) : (L.map (fun _=>1 : R→ℕ)).sum=L.length:=by
  induction L with
  | nil=> rfl
  | cons r L ih=> simp only [List.map_cons,List.sum_cons,List.length_cons,ih];omega

 theorem globalRecord_length (P : Pairing R) :
    (globalRecord P).length=Nat.card (Quotient (imageSetoid P Prod.fst)):=by
  have h:=componentRootRun_weight_sum (Fintype.card R) P ∅ (by simp) (fun _=>1)
  rw [sum_map_ones] at h
  simpa only [globalRecord,componentRun_eq_roots,List.length_map,missingCost,
    missingClasses_empty,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one,
    Nat.card_eq_fintype_card] using h

 theorem globalRecord_size_sum (P : Pairing R) :
    ((globalRecord P).map ComponentPacket.size).sum=Fintype.card R:=by
  have h:=componentRootRun_weight_sum (Fintype.card R) P ∅ (by simp)
    (fun C=>(quotientPhysicalSupport (imageSetoid P Prod.fst) C).card)
  have hf:=Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset R)
    (Finset.univ : Finset (Quotient (imageSetoid P Prod.fst))) (fun r=> Quotient.mk _ r)
  have hsum : (∑C : Quotient (imageSetoid P Prod.fst),
      (quotientPhysicalSupport (imageSetoid P Prod.fst) C).card)=Fintype.card R:=by
    simpa only [quotientPhysicalSupport,Finset.mem_univ,Finset.filter_true,
      Finset.card_univ] using hf
  calc
    ((globalRecord P).map ComponentPacket.size).sum=
        ((componentRootRun (Fintype.card R) P ∅).map
          (fun r=>(quotientPhysicalSupport (imageSetoid P Prod.fst) (Quotient.mk _ r)).card)).sum:=by
      simp only [globalRecord,componentRun_eq_roots,List.map_map,Function.comp_def,componentPacket,support]
    _=∑C : Quotient (imageSetoid P Prod.fst),
        (quotientPhysicalSupport (imageSetoid P Prod.fst) C).card:=by
      simpa only [missingCost,missingClasses_empty] using h
    _=Fintype.card R:=hsum

def PacketProfile (C : ComponentPacket R) : Prop:=
  2≤ C.size ∧ Even C.size ∧ discoveries C.word=C.size-1 ∧ closures C.word=C.size/2 ∧
    (∀j u,Event.close j u∈C.word→ j< C.size)

 theorem componentPacket_profile (P : Pairing R) (r : R) : PacketProfile (componentPacket P r):=by
  have he:=support_card_even P r
  have hp:=support_card_pos P r
  have hg : 2≤(support P r).card:=by obtain ⟨d,hd⟩:=he;omega
  exact ⟨hg,he,actual_component_profile P r _ rfl⟩

 theorem globalRecord_profiles (P : Pairing R) : ∀C∈globalRecord P,PacketProfile C:=by
  intro C hC
  rw [globalRecord,componentRun_eq_roots] at hC
  obtain ⟨r,_,hr⟩:=List.mem_map.mp hC
  subst C
  exact componentPacket_profile P r

omit [Fintype R] in
private theorem packet_size_charge (L : List (ComponentPacket R)) (h : ∀C∈L,PacketProfile C) :
    2*L.length≤(L.map ComponentPacket.size).sum:=by
  induction L with
  | nil=>simp
  | cons C L ih=>
    have hc:=(h C (List.mem_cons_self)).1
    have ht:=ih (fun D hD=>h D (List.mem_cons_of_mem _ hD))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

 theorem two_mul_components_le_rows (P : Pairing R) :
    2*Nat.card (Quotient (imageSetoid P Prod.fst))≤ Fintype.card R:=by
  have h:=packet_size_charge (globalRecord P) (globalRecord_profiles P)
  rw [globalRecord_length,globalRecord_size_sum] at h
  exact h

end EllipsoidFitting.Graph.MatchingEdges.CubicExploration

end
