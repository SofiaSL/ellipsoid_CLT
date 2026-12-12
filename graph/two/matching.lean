import graph.two.slot_row_mate_recovery
import graph.matching.fiber_uncut_row_label
import graph.seeded_quartic_row_map_count

/-!
# Matching

This module collects the following parts, each in its own section:

- `matching_normal_row_return`: An actual normal quartic row return consumes a full PT excess
- `matching_six_quartic_row_obstruction`: A six-slot normal row cannot have a quartic partner off large PT
- `matching_six_row_parity`: A genuine isolated six-slot row cannot hide in four-slot PT cells
- `matching_small_angle_network`: The actual commuting angle network after deleting large PT cells
- `matching_two_pair_excess`: Four genuine original ports in two angular pairs force excess four when every port is large and none of their Wick mates returns to these four ports. The single-component case contains eight distinct 
-/

/-! ## `matching_normal_row_return` -/

section

/-! # An actual normal quartic row return consumes a full PT excess

An internal original mate and its two angular neighbors exhaust a literal
quartic row. Its genuine mate-generated class has another row, hence a
crossing mate. This gives more than four slots in one PT component. Since
the true row-class fiber has only eight slots and every PT component has
at least four, the component is exactly that whole eight-slot fiber.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber FiniteIncidence
variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable local instance normalReturnQuotientFintype (r : Setoid X) : Fintype (Quotient r):=
  Fintype.ofFinite _
noncomputable local instance normalReturnImageQuotientFintype (r : Setoid Y) : Fintype (Quotient r):=
  Fintype.ofFinite _

 omit [Fintype X] [Fintype Y] in
 theorem pairSetoid_le_row_image (P T : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (hT : ∀x,f (T.val x)=f x) :
    pairSetoid P T≤ Setoid.ker (fun x=>Quotient.mk (imageSetoid P f) (f x)):=by
  apply sup_le
  · rintro x y (h|h)
    · exact congrArg (fun x=>Quotient.mk (imageSetoid P f) (f x)) h
    · rw [h]
      exact Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge y))
  · rintro x y (h|h)
    · exact congrArg (fun x=>Quotient.mk (imageSetoid P f) (f x)) h
    · rw [h]
      exact congrArg (Quotient.mk (imageSetoid P f)) (hT y)

noncomputable def rowClassSlotEquiv (P : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (R : Quotient (imageSetoid P f)) :
    {z : X //Quotient.mk (imageSetoid P f) (f z)=R}≃
      Σa : {a : Y //Quotient.mk (imageSetoid P f) a=R},{z : X //f z=a.val} where
  toFun z:=⟨⟨f z.val,z.property⟩,⟨z.val,rfl⟩⟩
  invFun z:=⟨z.2.val,by rw [z.2.property];exact z.1.property⟩
  left_inv z:=by rcases z with ⟨z,hz⟩;rfl
  right_inv z:=by
    rcases z with ⟨⟨a,ha⟩,⟨z,hz⟩⟩
    change f z=a at hz
    subst a
    rfl

 theorem rowClassSlot_card_eight (P : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (R : Quotient (imageSetoid P f))
    (hR : Nat.card {a : Y //Quotient.mk (imageSetoid P f) a=R}=2)
    (hdegree : ∀a,Quotient.mk (imageSetoid P f) a=R→ Nat.card {z : X //f z=a}=4) :
    Nat.card {z : X //Quotient.mk (imageSetoid P f) (f z)=R}=8:=by
  rw [Nat.card_congr (rowClassSlotEquiv P f R),Nat.card_sigma]
  calc
    _=∑_a : {a : Y //Quotient.mk (imageSetoid P f) a=R},4:=by
      apply Finset.sum_congr rfl
      intro a _
      exact hdegree a.val a.property
    _=8:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,←Nat.card_eq_fintype_card,hR]; omega

 theorem exists_row_cross_mate_of_class_card_two (P : Wick.Pairing (id : X→ X)) (f : X→ Y)
    (R : Quotient (imageSetoid P f))
    (hR : Nat.card {a : Y //Quotient.mk (imageSetoid P f) a=R}=2)
    (x : X) (hx : Quotient.mk (imageSetoid P f) (f x)=R) :
    ∃z : X,f z=f x ∧ f (P.val z)≠f x:=by
  by_contra hn
  have hself (z : X) (hz : f z=f x) : f (P.val z)=f x:=by
    by_contra hp
    exact hn ⟨z,hz,hp⟩
  have hle : imageSetoid P f≤ Setoid.ker (fun a : Y=>a=f x):=by
    apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge z=>
      change (f (P.val z)=f x)=(f z=f x)
      apply propext
      constructor
      · intro h
        have hh:=hself (P.val z) h
        simpa only [P.property.1] using hh
      · exact hself z
  have hall (a : {a : Y //Quotient.mk (imageSetoid P f) a=R}) : a.val=f x:=by
    have h:=hle (Quotient.exact (a.property.trans hx.symm))
    change (a.val=f x)=(f x=f x) at h
    simpa using h
  let : Subsingleton {a : Y //Quotient.mk (imageSetoid P f) a=R}:=
    ⟨fun a b=>Subtype.ext ((hall a).trans (hall b).symm)⟩
  have h : Nat.card {a : Y //Quotient.mk (imageSetoid P f) a=R}≤1:=
    Finite.card_le_one_iff_subsingleton.mpr inferInstance
  omega

 theorem normal_row_return_component_card_eight
    (P T : Wick.Pairing (id : X→ X)) (hPT : ∀z,P.val z≠T.val z)
    (f : X→ Y) (hT : ∀z,f (T.val z)=f z)
    (R : Quotient (imageSetoid P f))
    (hR : Nat.card {a : Y //Quotient.mk (imageSetoid P f) a=R}=2)
    (hdegree : ∀a,Quotient.mk (imageSetoid P f) a=R→ Nat.card {z : X //f z=a}=4)
    (x : X) (hx : Quotient.mk (imageSetoid P f) (f x)=R) (hreturn : f (P.val x)=f x) :
    Nat.card {z : X //Quotient.mk (pairSetoid P T) z=Quotient.mk (pairSetoid P T) x}=8:=by
  let C:=Quotient.mk (pairSetoid P T) x
  let S : Finset X:={x,P.val x,T.val x,T.val (P.val x)}
  have hp : P.val x≠x:=P.property.2 x
  have ht : T.val x≠x:=T.property.2 x
  have hpt : P.val x≠T.val x:=hPT x
  have hTPx : T.val (P.val x)≠x:=by
    intro h
    have hh:=congrArg T.val h
    rw [T.property.1] at hh
    exact hpt hh
  have hTPp : T.val (P.val x)≠P.val x:=T.property.2 _
  have hTPt : T.val (P.val x)≠T.val x:=fun h=>hp (T.val.injective h)
  have hS : S.card=4:=by
    simp [S,hpt,Ne.symm hp,Ne.symm ht,
      Ne.symm hTPx,Ne.symm hTPp,Ne.symm hTPt]
  have hP (z : X) : Quotient.mk (pairSetoid P T) (P.val z)=Quotient.mk (pairSetoid P T) z:=
    Quotient.sound ((le_sup_left : matchingSetoid P≤ pairSetoid P T) (Or.inr rfl))
  have hA (z : X) : Quotient.mk (pairSetoid P T) (T.val z)=Quotient.mk (pairSetoid P T) z:=
    Quotient.sound ((le_sup_right : matchingSetoid T≤ pairSetoid P T) (Or.inr rfl))
  have hsubrow : S⊆Finset.univ.filter (fun z=>f z=f x):=by
    intro z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hreturn⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT x⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hT (P.val x)).trans hreturn⟩
  have hrowcard : (Finset.univ.filter (fun z=>f z=f x)).card=4:=by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using hdegree (f x) hx
  have heq : S=Finset.univ.filter (fun z=>f z=f x):=
    Finset.eq_of_subset_of_card_le hsubrow (by omega)
  have hrow (z : X) (hz : f z=f x) : Quotient.mk (pairSetoid P T) z=C:=by
    have hs : z∈S:=by rw [heq];exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl
    · rfl
    · exact hP x
    · exact hA x
    · exact (hA (P.val x)).trans (hP x)
  obtain ⟨z,hz,hcross⟩:=exists_row_cross_mate_of_class_card_two P f R hR x hx
  have hPC : Quotient.mk (pairSetoid P T) (P.val z)=C:=(hP z).trans (hrow z hz)
  have hnS : P.val z∉S:=by
    intro h
    have hh:=Finset.mem_filter.mp (hsubrow h)
    exact hcross hh.2
  have hfive : 5≤ Nat.card {z : X //Quotient.mk (pairSetoid P T) z=C}:=by
    have hsub : insert (P.val z) S⊆Finset.univ.filter (fun y=>Quotient.mk (pairSetoid P T) y=C):=by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hPC⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrow y (Finset.mem_filter.mp (hsubrow hy)).2⟩
    have hc:=Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnS,hS] at hc
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using hc
  have hle:=pairSetoid_le_row_image P T f hT
  have hwhole (y : X) (hy : Quotient.mk (imageSetoid P f) (f y)=R) :
      Quotient.mk (pairSetoid P T) y=C:=by
    by_contra hn
    let D:=Quotient.mk (pairSetoid P T) y
    have hfour:=matching_join_fiber_card_ge_four P T hPT D
    have hdis : Disjoint (Finset.univ.filter (fun z=>Quotient.mk (pairSetoid P T) z=C))
        (Finset.univ.filter (fun z=>Quotient.mk (pairSetoid P T) z=D)):=by
      apply Finset.disjoint_left.mpr
      intro z hz hw
      exact hn ((Finset.mem_filter.mp hw).2.symm.trans (Finset.mem_filter.mp hz).2)
    have hsub : (Finset.univ.filter (fun z=>Quotient.mk (pairSetoid P T) z=C))∪
        (Finset.univ.filter (fun z=>Quotient.mk (pairSetoid P T) z=D))⊆
        Finset.univ.filter (fun z=>Quotient.mk (imageSetoid P f) (f z)=R):=by
      intro z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_union.mp hz with hz|hz
      · exact (hle (Quotient.exact (Finset.mem_filter.mp hz).2)).trans hx
      · exact (hle (Quotient.exact (Finset.mem_filter.mp hz).2)).trans hy
    have hc:=Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis] at hc
    have htotal:=rowClassSlot_card_eight P f R hR hdegree
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype] at hfive hfour htotal
    change 4≤(Finset.univ.filter (fun z : X=>Quotient.mk (pairSetoid P T) z=D)).card at hfour
    omega
  have hi (z : X) : Quotient.mk (pairSetoid P T) z=C↔Quotient.mk (imageSetoid P f) (f z)=R:=by
    constructor
    · intro hz
      exact (hle (Quotient.exact hz)).trans hx
    · exact hwhole z
  exact (Nat.card_congr (Equiv.subtypeEquivRight hi)).trans (rowClassSlot_card_eight P f R hR hdegree)

noncomputable def normalRowReturnClasses (P : Wick.Pairing (id : X→ X)) (f : X→ Y) :
    Finset (Quotient (imageSetoid P f)):=Finset.univ.filter (fun R=>
      Nat.card {a : Y //Quotient.mk (imageSetoid P f) a=R}=2 ∧
      (∀a,Quotient.mk (imageSetoid P f) a=R→ Nat.card {z : X //f z=a}=4) ∧
      ∃x : X,Quotient.mk (imageSetoid P f) (f x)=R ∧ f (P.val x)=f x)

 theorem four_mul_normalRowReturns_add_components_le_slots
    (P T : Wick.Pairing (id : X→ X)) (hPT : ∀z,P.val z≠T.val z)
    (f : X→ Y) (hT : ∀z,f (T.val z)=f z) :
    4*(normalRowReturnClasses P f).card+4*Nat.card (Quotient (pairSetoid P T))≤ Nat.card X:=by
  let U:=(normalRowReturnClasses P f)
  have hpred (u : U) :
      Nat.card {a : Y //Quotient.mk (imageSetoid P f) a=u.val}=2 ∧
      (∀a,Quotient.mk (imageSetoid P f) a=u.val→ Nat.card {z : X //f z=a}=4) ∧
      ∃x : X,Quotient.mk (imageSetoid P f) (f x)=u.val ∧ f (P.val x)=f x:=
    (Finset.mem_filter.mp u.property).2
  let x (u : U):=Classical.choose (hpred u).2.2
  have hx (u : U) : Quotient.mk (imageSetoid P f) (f (x u))=u.val ∧ f (P.val (x u))=f (x u):=
    Classical.choose_spec (hpred u).2.2
  let C (u : U):=Quotient.mk (pairSetoid P T) (x u)
  have hle:=pairSetoid_le_row_image P T f hT
  have hC : Function.Injective C:=by
    intro u v h
    apply Subtype.ext
    exact (hx u).1.symm.trans ((hle (Quotient.exact h)).trans (hx v).1)
  let F:=(Finset.univ : Finset U).image C
  have hFcard : F.card=(normalRowReturnClasses P f).card:=by
    rw [Finset.card_image_of_injective _ hC]
    simp only [Finset.card_univ,Fintype.card_coe]
    rfl
  have he (c : Quotient (pairSetoid P T)) (hc : c∈F) :
      Nat.card {z : X //Quotient.mk (pairSetoid P T) z=c}=8:=by
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hc
    exact normal_row_return_component_card_eight P T hPT f hT u.val
      (hpred u).1 (hpred u).2.1 (x u) (hx u).1 (hx u).2
  have hb (c : Quotient (pairSetoid P T)) :
      4+(if c∈F then 4 else 0)≤ Nat.card {z : X //Quotient.mk (pairSetoid P T) z=c}:=by
    by_cases hc : c∈F
    · rw [ite_eq_left hc,he c hc]
    · simpa only [ite_eq_right hc,add_zero] using matching_join_fiber_card_ge_four P T hPT c
  have hs:=Finset.sum_le_sum (s:=Finset.univ)
    (fun c (_ : c∈(Finset.univ : Finset (Quotient (pairSetoid P T))))=>hb c)
  have htotal : (∑c : Quotient (pairSetoid P T),
      Nat.card {z : X //Quotient.mk (pairSetoid P T) z=c})=Nat.card X:=by
    simpa only [Nat.card_sigma] using Nat.card_congr
      (Equiv.sigmaFiberEquiv (fun z : X=>Quotient.mk (pairSetoid P T) z))
  rw [htotal,Finset.sum_add_distrib,Finset.sum_ite_mem_eq] at hs
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,←Nat.card_eq_fintype_card] at hs
  rw [hFcard] at hs
  omega

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `matching_six_quartic_row_obstruction` -/

section

/-! # A six-slot normal row cannot have a quartic partner off large PT

The true row-class fiber consists of ten original slots. Every PT
component meeting the six-slot row has four slots when that row avoids
the computed large support. A component missing that row lies in the
quartic partner and therefore also has four slots. The resulting exact
partition of ten into four-point fibers is impossible.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber FiniteIncidence
variable {X Y : Type*} [Fintype X] [Fintype Y]
noncomputable local instance sixQuarticQuotientFintype (r : Setoid X) : Fintype (Quotient r):=
  Fintype.ofFinite _

 omit [Fintype Y] in
 theorem six_quartic_row_has_large_pair_slot
    (P T : Wick.Pairing (id : X→ X)) (hPT : ∀z,P.val z≠T.val z)
    (f : X→ Y) (hT : ∀z,f (T.val z)=f z)
    (R : Quotient (imageSetoid P f)) (r s : Y) (hrs : r≠s)
    (hr : Quotient.mk (imageSetoid P f) r=R)
    (hs : Quotient.mk (imageSetoid P f) s=R)
    (hrows : ∀a,Quotient.mk (imageSetoid P f) a=R→ a=r ∨ a=s)
    (hrcard : Nat.card {z : X //f z=r}=6)
    (hscard : Nat.card {z : X //f z=s}=4) :
    ∃z : X,f z=r ∧ z∈largePairSlots P T:=by
  classical
  by_contra hn
  have hroot (z : X) (hz : f z=r) : z∉largePairSlots P T:=by
    intro h
    exact hn ⟨z,hz,h⟩
  let U : Finset X:=Finset.univ.filter (fun z=>Quotient.mk (imageSetoid P f) (f z)=R)
  let A : Finset X:=Finset.univ.filter (fun z=>f z=r)
  let B : Finset X:=Finset.univ.filter (fun z=>f z=s)
  have hU : U=A∪B:=by
    ext z
    simp only [U,A,B,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    constructor
    · exact hrows (f z)
    · rintro (h|h)
      · exact (congrArg (Quotient.mk (imageSetoid P f)) h).trans hr
      · exact (congrArg (Quotient.mk (imageSetoid P f)) h).trans hs
  have hdis : Disjoint A B:=by
    apply Finset.disjoint_left.mpr
    intro z ha hb
    exact hrs ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have ha : A.card=6:=by
    simpa only [A,Nat.card_eq_fintype_card,Fintype.card_subtype] using hrcard
  have hb : B.card=4:=by
    simpa only [B,Nat.card_eq_fintype_card,Fintype.card_subtype] using hscard
  have hten : U.card=10:=by
    rw [hU,Finset.card_union_of_disjoint hdis,ha,hb]
  let F : Finset (Quotient (pairSetoid P T)):=U.image (Quotient.mk (pairSetoid P T))
  have hle:=pairSetoid_le_row_image P T f hT
  have hUF (z : X) : Quotient.mk (pairSetoid P T) z∈F ↔ z∈U:=by
    constructor
    · intro hz
      obtain ⟨y,hy,he⟩:=Finset.mem_image.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hle (Quotient.exact he.symm)).trans (Finset.mem_filter.mp hy).2⟩
    · intro hz
      exact Finset.mem_image.mpr ⟨z,hz,rfl⟩
  have hfour (C : Quotient (pairSetoid P T)) (hC : C∈F) :
      matchingPairComponentCard P T C=4:=by
    obtain ⟨x,hx,hxC⟩:=Finset.mem_image.mp hC
    have hxmin : Quotient.mk (imageSetoid P f) (f x)=R:=(Finset.mem_filter.mp hx).2
    have hmin:=matching_join_fiber_card_ge_four P T hPT C
    change 4 ≤ matchingPairComponentCard P T C at hmin
    by_cases hc : ∃y : X,Quotient.mk (pairSetoid P T) y=C ∧ f y=r
    · obtain ⟨y,hy,hyr⟩:=hc
      have hnlarge : ¬4 < matchingPairComponentCard P T C:=by
        intro h
        apply hroot y hyr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,by simpa only [hy] using h⟩⟩
      omega
    · have hsfiber (z : X) (hz : Quotient.mk (pairSetoid P T) z=C) : f z=s:=by
        have hzr : Quotient.mk (imageSetoid P f) (f z)=R:=
          (hle (Quotient.exact (hz.trans hxC.symm))).trans hxmin
        rcases hrows (f z) hzr with h|h
        · exact False.elim (hc ⟨z,hz,h⟩)
        · exact h
      let E : {z : X //Quotient.mk (pairSetoid P T) z=C}↪{z : X //f z=s}:=
        ⟨fun z=>⟨z.val,hsfiber z.val z.property⟩,by
          intro z w h
          exact Subtype.ext (congrArg (fun a : {z : X //f z=s}=>a.val) h)⟩
      have hh:=Nat.card_le_card_of_injective E E.injective
      change matchingPairComponentCard P T C≤ Nat.card {z : X //f z=s} at hh
      omega
  have hsum:=Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset X)
    F (Quotient.mk (pairSetoid P T))
  have hfilter : (Finset.univ.filter (fun z=>Quotient.mk (pairSetoid P T) z∈F))=U:=by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hUF]
  rw [hfilter] at hsum
  have hsum' : (∑C∈F,matchingPairComponentCard P T C)=U.card:=by
    simpa only [matchingPairComponentCard,Nat.card_eq_fintype_card,Fintype.card_subtype] using hsum
  have heq : (∑C∈F,matchingPairComponentCard P T C)=4*F.card:=by
    calc
      _=∑_C∈F,4:=by
        apply Finset.sum_congr rfl
        intro C hC
        exact hfour C hC
      _=_:=by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id];omega
  omega

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `matching_six_row_parity` -/

section

/-! # A genuine isolated six-slot row cannot hide in four-slot PT cells

The four-divisibility is derived by restricting the two actual matchings
and summing their genuine component fibers. The physical-row sum then
counts six slots at the selected row and four at every other row in its
actual generated class. No Euler or parity certificate is supplied.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber FiniteIncidence
variable {X R C : Type*} [Fintype X] [Fintype R]
noncomputable local instance sixParityQuotientFintype {A : Type*} [Finite A] (s : Setoid A) : Fintype (Quotient s):=
  Fintype.ofFinite _

 theorem closedFiber_card_four_dvd (P T : Wick.Pairing (id : X→ X))
    (hPT : ∀z,P.val z≠T.val z) (f : X→ C)
    (hP : ∀z,f (P.val z)=f z) (hT : ∀z,f (T.val z)=f z) (c : C)
    (hsmall : ∀z,f z=c→ z∉largePairSlots P T) :
    4∣Nat.card {z : X //f z=c}:=by
  let PC:=closedFiberMatching P f hP c
  let TC:=closedFiberMatching T f hT c
  have hcard (K : Quotient (pairSetoid PC TC)) : matchingPairComponentCard PC TC K=4:=by
    obtain ⟨z,hz⟩:=Quotient.exists_rep K
    have hg:=matching_join_fiber_card_ge_four P T hPT (Quotient.mk (pairSetoid P T) z.val)
    change 4 ≤ matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) z.val) at hg
    have hn:=hsmall z.val z.property
    simp only [largePairSlots,largePairComponents,Finset.mem_filter,Finset.mem_univ,true_and] at hn
    have he : matchingPairComponentCard P T (Quotient.mk (pairSetoid P T) z.val)=4:=by omega
    rw [←hz]
    exact (matchingPairComponentCard_closedFiber_at P T f hP hT c z).trans he
  have hs : (∑K : Quotient (pairSetoid PC TC),matchingPairComponentCard PC TC K)=
      Nat.card {z : X //f z=c}:=by
    simpa only [matchingPairComponentCard,Nat.card_sigma] using Nat.card_congr
      (Equiv.sigmaFiberEquiv (Quotient.mk (pairSetoid PC TC)))
  simp only [hcard,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
    Nat.cast_id] at hs
  refine ⟨Nat.card (Quotient (pairSetoid PC TC)),?_⟩
  simpa only [Nat.mul_comm] using hs.symm

private noncomputable def classRowSlotFiberEquiv (s : Setoid R) (f : X→ R) (K : Quotient s)
    (a : {r : R //Quotient.mk s r=K}) :
    {z : {z : X //Quotient.mk s (f z)=K} //
      (⟨f z.val,z.property⟩ : {r : R //Quotient.mk s r=K})=a}≃{z : X //f z=a.val} where
  toFun z:=⟨z.val.val,congrArg Subtype.val z.property⟩
  invFun z:=⟨⟨z.val,(congrArg (Quotient.mk s) z.property).trans a.property⟩,Subtype.ext z.property⟩
  left_inv z:=by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv z:=by apply Subtype.ext;rfl

 theorem class_slot_card_of_single_six_row (s : Setoid R) (f : X→ R) (r : R)
    (hdegree : ∀a,s.r a r→ Nat.card {z : X //f z=a}=if a=r then 6 else 4) :
    Nat.card {z : X //Quotient.mk s (f z)=Quotient.mk s r}=
      4*Nat.card {a : R //Quotient.mk s a=Quotient.mk s r}+2:=by
  let K:=Quotient.mk s r
  let U:={z : X //Quotient.mk s (f z)=K}
  let A:={a : R //Quotient.mk s a=K}
  let g : U→ A:=fun z=>⟨f z.val,z.property⟩
  have hs:=Nat.card_congr (Equiv.sigmaFiberEquiv g)
  rw [Nat.card_sigma] at hs
  have ht : Nat.card U=∑a : A,(if a.val=r then (6 : ℕ) else 4):=by
    rw [←hs]
    apply Finset.sum_congr rfl
    intro a _
    rw [Nat.card_congr (classRowSlotFiberEquiv s f K a),hdegree a.val (Quotient.exact a.property)]
  let a0 : A:=⟨r,rfl⟩
  have ha (a : A) : a.val=r ↔ a=a0:=⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
  have hb (a : A) : (if a.val=r then (6 : ℕ) else 4)=4+(if a=a0 then 2 else 0):=by
    by_cases hr : a.val=r
    · have he : a=a0:=(ha a).mp hr
      rw [ite_eq_left hr,ite_eq_left he]
    · have he : a≠a0:=(ha a).not.mp hr
      rw [ite_eq_right hr,ite_eq_right he]
  have hsingle : (∑a : A,if a=a0 then (2 : ℕ) else 0)=2:=by
    calc
      _=(if a0=a0 then (2 : ℕ) else 0):=Finset.sum_eq_single a0
        (by intro b _ hne;rw [ite_eq_right hne])
        (by intro hn;exact False.elim (hn (Finset.mem_univ _)))
      _=2:=ite_eq_left rfl
  calc
    _=∑a : A,(if a.val=r then (6 : ℕ) else 4):=ht
    _=∑a : A,(4+(if a=a0 then (2 : ℕ) else 0)):=Finset.sum_congr rfl (fun a _=>hb a)
    _=4*Nat.card A+2:=by
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        hsingle,←Nat.card_eq_fintype_card,Nat.cast_id]
      ring

 theorem single_six_row_forces_large_component (P T : Wick.Pairing (id : X→ X)) (f : X→ R)
    (hPT : ∀z,P.val z≠T.val z) (hT : ∀z,f (T.val z)=f z) (r : R)
    (hdegree : ∀a,(imageSetoid P f).r a r→ Nat.card {z : X //f z=a}=if a=r then 6 else 4) :
    ∃z,(imageSetoid P f).r (f z) r ∧ z∈largePairSlots P T:=by
  by_contra hn
  let L : X→ Quotient (imageSetoid P f):=fun z=>Quotient.mk _ (f z)
  have hP (z : X) : L (P.val z)=L z:=Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge z))
  have hT' (z : X) : L (T.val z)=L z:=congrArg (Quotient.mk _) (hT z)
  have hsmall (z : X) (hz : L z=Quotient.mk _ r) : z∉largePairSlots P T:=by
    intro hl
    exact hn ⟨z,Quotient.exact hz,hl⟩
  have hd:=closedFiber_card_four_dvd P T hPT L hP hT' (Quotient.mk _ r) hsmall
  have hc:=class_slot_card_of_single_six_row (imageSetoid P f) f r hdegree
  rcases hd with ⟨n,hn⟩
  change Nat.card {z : X //Quotient.mk (imageSetoid P f) (f z)=Quotient.mk _ r}=4*n at hn
  omega

end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `matching_small_angle_network` -/

section

/-! # The actual commuting angle network after deleting large PT cells

The removed original domain is exactly the computed union of large PT
components. Both original matchings preserve it and its complement. On
that complement genuine four-slot commutation supplies an angle matching.
Every physical row avoiding the removed domain retains its exact original
fiber, so a quartic row becomes a literal two-port internal angle row.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.SmallAngularNetwork
open MatchingFiber FiniteIncidence
variable {X R : Type*} [Fintype X]

 theorem large_mate_iff (P T : Wick.Pairing (id : X→ X)) (x : X) :
    P.val x∈largePairSlots P T ↔ x∈largePairSlots P T:=by
  have he : Quotient.mk (pairSetoid P T) (P.val x)=Quotient.mk (pairSetoid P T) x:=
    Quotient.sound ((le_sup_left : matchingSetoid P≤ pairSetoid P T) (Or.inr rfl))
  simp only [largePairSlots,Finset.mem_filter,Finset.mem_univ,true_and,he]

 theorem large_angular_iff (P T : Wick.Pairing (id : X→ X)) (x : X) :
    T.val x∈largePairSlots P T ↔ x∈largePairSlots P T:=by
  have he : Quotient.mk (pairSetoid P T) (T.val x)=Quotient.mk (pairSetoid P T) x:=
    Quotient.sound ((le_sup_right : matchingSetoid T≤ pairSetoid P T) (Or.inr rfl))
  simp only [largePairSlots,Finset.mem_filter,Finset.mem_univ,true_and,he]

abbrev Slot (P T : Wick.Pairing (id : X→ X)):={x : X //x∉largePairSlots P T}

noncomputable def raw (P T : Wick.Pairing (id : X→ X)) : Wick.Pairing (id : Slot P T→ Slot P T):=by
  let F : Slot P T→ Slot P T:=fun x=>⟨P.val x.val,fun hl=>x.property ((large_mate_iff P T x.val).mp hl)⟩
  have hi : Function.Involutive F:=fun x=>Subtype.ext (P.property.1 x.val)
  exact ⟨hi.toPerm F,hi,fun x hx=>P.property.2 x.val (congrArg Subtype.val hx)⟩

noncomputable def angular (P T : Wick.Pairing (id : X→ X)) : Wick.Pairing (id : Slot P T→ Slot P T):=by
  let F : Slot P T→ Slot P T:=fun x=>⟨T.val x.val,fun hl=>x.property ((large_angular_iff P T x.val).mp hl)⟩
  have hi : Function.Involutive F:=fun x=>Subtype.ext (T.property.1 x.val)
  exact ⟨hi.toPerm F,hi,fun x hx=>T.property.2 x.val (congrArg Subtype.val hx)⟩

 theorem raw_val (P T : Wick.Pairing (id : X→ X)) (x : Slot P T) : ((raw P T).val x).val=P.val x.val:=rfl
 theorem angular_val (P T : Wick.Pairing (id : X→ X)) (x : Slot P T) : ((angular P T).val x).val=T.val x.val:=rfl

 theorem commute (P T : Wick.Pairing (id : X→ X)) (hn : ∀x,P.val x≠T.val x) (x : Slot P T) :
    (raw P T).val ((angular P T).val x)=(angular P T).val ((raw P T).val x):=
  Subtype.ext (pairMatchings_commute_of_not_mem_largePairSlots P T hn x.val x.property)

 theorem no_common (P T : Wick.Pairing (id : X→ X)) (hn : ∀x,P.val x≠T.val x) (x : Slot P T) :
    (raw P T).val x≠(angular P T).val x:=fun he=>hn x.val (congrArg Subtype.val he)

noncomputable def angleMatching (P T : Wick.Pairing (id : X→ X)) (hn : ∀x,P.val x≠T.val x) :
    Wick.Pairing (id : Edge (angular P T)→ Edge (angular P T)):=
  AngularQuotient.pairing (raw P T) (angular P T) (commute P T hn) (no_common P T hn)

noncomputable def row (P T : Wick.Pairing (id : X→ X)) (f : X→ R) : Edge (angular P T)→ R:=
  AngularQuotient.row (angular P T) (fun x : Slot P T=>f x.val)

 theorem rowSetoid_eq (P T : Wick.Pairing (id : X→ X)) (hn : ∀x,P.val x≠T.val x)
    (f : X→ R) (hT : ∀x,f (T.val x)=f x) :
    imageSetoid (angleMatching P T hn) (row P T f)=imageSetoid (raw P T) (fun x : Slot P T=>f x.val):=
  AngularQuotient.rowSetoid_eq (raw P T) (angular P T) (commute P T hn) (no_common P T hn)
    (fun x : Slot P T=>f x.val) (fun x=>hT x.val)

noncomputable def untouchedRowFiberEquiv (P T : Wick.Pairing (id : X→ X)) (f : X→ R)
    (B : Finset R) (hB : ∀x,x∈largePairSlots P T→ f x∈B) (r : R) (hr : r∉B) :
    {x : Slot P T //f x.val=r}≃{x : X //f x=r} where
  toFun x:=⟨x.val.val,x.property⟩
  invFun x:=⟨⟨x.val,fun hl=>hr (x.property ▸ hB x.val hl)⟩,x.property⟩
  left_inv x:=by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv x:=by apply Subtype.ext;rfl

 theorem untouched_row_angle_card (P T : Wick.Pairing (id : X→ X)) (f : X→ R)
    (hT : ∀x,f (T.val x)=f x) (B : Finset R) (hB : ∀x,x∈largePairSlots P T→ f x∈B)
    (r : R) (hr : r∉B) (hfour : Nat.card {x : X //f x=r}=4) :
    Nat.card {e : Edge (angular P T) //row P T f e=r}=2:=by
  have hs:=AngularQuotient.rowSlot_card (angular P T) (fun x : Slot P T=>f x.val) (fun x=>hT x.val) r
  have he:=Nat.card_congr (untouchedRowFiberEquiv P T f B hB r hr)
  change Nat.card {x : Slot P T //f x.val=r}=2*Nat.card {e : Edge (angular P T) //row P T f e=r} at hs
  omega

end EllipsoidFitting.Graph.MatchingEdges.SmallAngularNetwork

end

/-! ## `matching_two_pair_excess` -/

section

/-! Four genuine original ports in two angular pairs force excess four
when every port is large and none of their Wick mates returns to these
four ports. The single-component case contains eight distinct ports;
the two-component case uses actual even component cardinalities. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges
open MatchingFiber
variable {V : Type*} [Fintype V]

 theorem matchingPairExcess_ge_four_of_two_pairs
    (P T : Wick.Pairing (id : V→ V)) (hPT : ∀v,P.val v≠T.val v)
    (F : QuarticRowPort→ V) (hF : Function.Injective F)
    (hT : ∀i j,T.val (F (i,j))=F (i,j.rev))
    (hPF : ∀p q,P.val (F p)≠F q)
    (hlarge : ∀p,F p∈largePairSlots P T) :
    4 ≤ matchingPairExcess P T:=by
  classical
  let C : Fin 2→ Quotient (pairSetoid P T):=fun i=>Quotient.mk _ (F (i,0))
  have hclass (i j : Fin 2) : Quotient.mk (pairSetoid P T) (F (i,j))=C i:=by
    fin_cases j
    · rfl
    · have h:=pairClass_angular P T (F (i,0))
      rw [hT] at h
      exact h
  by_cases hc : C 0=C 1
  · have hFc (p : QuarticRowPort) : Quotient.mk (pairSetoid P T) (F p)=C 0:=by
      rcases p with ⟨i,j⟩
      fin_cases i
      · exact hclass 0 j
      · exact (hclass 1 j).trans hc.symm
    let G : Fin 2×QuarticRowPort→ V:=fun p=>if p.1=0 then F p.2 else P.val (F p.2)
    have hGi : Function.Injective G:=by
      rintro ⟨i,p⟩ ⟨j,q⟩ he
      fin_cases i <;> fin_cases j <;>
        simp only [G] at he
      · exact Prod.ext rfl (hF he)
      · exact False.elim (hPF q p he.symm)
      · exact False.elim (hPF p q he)
      · exact Prod.ext rfl (hF (P.val.injective he))
    have hGc (p : Fin 2×QuarticRowPort) : Quotient.mk (pairSetoid P T) (G p)=C 0:=by
      rcases p with ⟨i,p⟩
      fin_cases i
      · exact hFc p
      · exact (pairClass_mate P T (F p)).trans (hFc p)
    let e : Fin 2×QuarticRowPort→{v : V //Quotient.mk (pairSetoid P T) v=C 0}:=
      fun p=>⟨G p,hGc p⟩
    have hei : Function.Injective e:=fun p q h=>hGi (congrArg Subtype.val h)
    have hcard:=Nat.card_le_card_of_injective e hei
    simp only [QuarticRowPort,Nat.card_prod,Nat.card_fin] at hcard
    have hex:=matchingPairExcess_ge_component P T hPT (C 0)
    change 8 ≤ matchingPairComponentCard P T (C 0) at hcard
    omega
  · have h0 : 4 < matchingPairComponentCard P T (C 0):=by
      have h:=hlarge (0,0)
      simpa only [largePairSlots,largePairComponents,Finset.mem_filter,Finset.mem_univ,true_and,C] using h
    have h1 : 4 < matchingPairComponentCard P T (C 1):=by
      have h:=hlarge (1,0)
      simpa only [largePairSlots,largePairComponents,Finset.mem_filter,Finset.mem_univ,true_and,C] using h
    exact matchingPairExcess_ge_four_of_two_large P T hPT (C 0) (C 1) hc h0 h1

end EllipsoidFitting.Graph.MatchingEdges

end
