import graph.alternating.matching
import graph.quartic.row_cycle
import graph.two.matching

/-!
# Matching whole component recovery

This module collects the following parts, each in its own section:

- `matching_quartic_component`: A genuine unanchored quartic component in fixed original coordinates
- `matching_six_anchor_budget`: Sole six-slot anchor classes are genuine exceptional classes
- `matching_whole_component_recovery`: Canonical alternating recovery by entire genuine row and circle classes
-/

/-! ## `matching_quartic_component` -/

section

/-! # A genuine unanchored quartic component in fixed original coordinates

Only the selected actual generated row component is used from P. The
remaining good physical rows receive an internal auxiliary pairing. This
makes the chart domain fixed for comparing two original matchings, while
all original source/root slots remain outside the auxiliary construction.
The selected component is not assumed to be a separately chosen cycle.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical.QuarticComponent
open MatchingFiber FiniteIncidence
variable {X R : Type*} [Fintype X] [Fintype R]
abbrev GoodRow (D : Data X R):={r : R //r∉D.badRows}
abbrev Slot (D : Data X R):=QuarticCycle.Slot (GoodRow D)

noncomputable def original (D : Data X R) (z : Slot D) : X:=
  (D.chart z.1.1.val z.1.1.property (z.1.2,z.2)).val

 theorem original_row (D : Data X R) (z : Slot D) : D.row (original D z)=z.1.1.val:=
  (D.chart z.1.1.val z.1.1.property (z.1.2,z.2)).property

private theorem original_inj (D : Data X R) : Function.Injective (original D):=by
  rintro ⟨⟨r,a⟩,u⟩ ⟨⟨s,b⟩,v⟩ h
  have hr : r.val=s.val:=(original_row D _).symm.trans ((congrArg D.row h).trans (original_row D _))
  have he : r=s:=Subtype.ext hr
  subst s
  have hp : (a,u)=(b,v):=(D.chart r.val r.property).injective (Subtype.ext h)
  exact congrArg (fun p : Fin 2×Fin 2=>((r,p.1),p.2)) hp

noncomputable def goodChart (D : Data X R) : Slot D≃{x : X //D.row x∉D.badRows}:=
  Equiv.ofBijective (fun z=>⟨original D z,(original_row D z).symm ▸ z.1.1.property⟩) ⟨by
    intro z w h
    exact original_inj D (congrArg Subtype.val h),by
    intro x
    let r : GoodRow D:=⟨D.row x.val,x.property⟩
    let p:=(D.chart r.val r.property).symm ⟨x.val,rfl⟩
    refine ⟨((r,p.1),p.2),?_⟩
    have hval : original D ((r,p.1),p.2)=x.val:=
      congrArg (fun y : {z : X //D.row z=r.val}=>y.val)
        ((D.chart r.val r.property).apply_symm_apply ⟨x.val,rfl⟩)
    exact Subtype.ext hval⟩

 theorem goodChart_val (D : Data X R) (z : Slot D) : (goodChart D z).val=original D z:=rfl

 theorem original_chart_symm (D : Data X R) (x : {x : X //D.row x∉D.badRows}) :
    original D ((goodChart D).symm x)=x.val:=congrArg Subtype.val ((goodChart D).apply_symm_apply x)

 theorem chart_symm_row (D : Data X R) (x : {x : X //D.row x∉D.badRows}) :
    (((goodChart D).symm x).1.1).val=D.row x.val:=
  (original_row D _).symm.trans (congrArg D.row (original_chart_symm D x))

 theorem original_flip (D : Data X R) (z : Slot D) :
    original D (QuarticCycle.flip z)=D.angular.val (original D z):=by
  change (D.chart z.1.1.val z.1.1.property (z.1.2,z.2.rev)).val=
    D.angular.val (D.chart z.1.1.val z.1.1.property (z.1.2,z.2)).val
  exact D.chart_flip _ _ (z.1.2,z.2)

abbrev Selected (D : Data X R) (P : Wick.Pairing (id : X→ X)) (r : R) (z : Slot D) : Prop:=
  (imageSetoid P D.row).r z.1.1.val r

private theorem mate_selected (D : Data X R) (P : Wick.Pairing (id : X→ X)) (r : R)
    (z : Slot D) (hz : Selected D P r z) :
    (imageSetoid P D.row).r (D.row (P.val (original D z))) r:=by
  apply (imageSetoid P D.row).trans (Relation.EqvGen.rel _ _ (EdgeStep.edge (original D z)))
  simpa only [original_row] using hz

private def baseline (D : Data X R) (z : Slot D) : Slot D:=((z.1.1,z.1.2.rev),z.2)

noncomputable def auxiliaryMate (D : Data X R) (P : Wick.Pairing (id : X→ X)) (r : R)
    (havoid : ∀a,(imageSetoid P D.row).r a r→ a∉D.badRows) (z : Slot D) : Slot D:=
  if h : Selected D P r z then
    (goodChart D).symm ⟨P.val (original D z),havoid _ (mate_selected D P r z h)⟩
  else baseline D z

 theorem auxiliaryMate_original (D : Data X R) (P : Wick.Pairing (id : X→ X)) (r : R)
    (havoid : ∀a,(imageSetoid P D.row).r a r→ a∉D.badRows) (z : Slot D)
    (hz : Selected D P r z) :
    original D (auxiliaryMate D P r havoid z)=P.val (original D z):=by
  rw [auxiliaryMate,dite_eq_left hz,original_chart_symm]

 theorem auxiliaryMate_selected_iff (D : Data X R) (P : Wick.Pairing (id : X→ X)) (r : R)
    (havoid : ∀a,(imageSetoid P D.row).r a r→ a∉D.badRows) (z : Slot D) :
    Selected D P r (auxiliaryMate D P r havoid z) ↔ Selected D P r z:=by
  by_cases hz : Selected D P r z
  · refine ⟨fun _=>hz,fun _=>?_⟩
    change (imageSetoid P D.row).r _ r
    rw [←original_row D (auxiliaryMate D P r havoid z),auxiliaryMate_original D P r havoid z hz]
    exact mate_selected D P r z hz
  · rw [auxiliaryMate,dite_eq_right hz]
    exact Iff.rfl

 theorem auxiliaryMate_involutive (D : Data X R) (P : Wick.Pairing (id : X→ X)) (r : R)
    (havoid : ∀a,(imageSetoid P D.row).r a r→ a∉D.badRows) :
    Function.Involutive (auxiliaryMate D P r havoid):=by
  intro z
  by_cases hz : Selected D P r z
  · apply original_inj D
    rw [auxiliaryMate_original D P r havoid _ ((auxiliaryMate_selected_iff D P r havoid z).mpr hz),
      auxiliaryMate_original D P r havoid z hz,P.property.1]
  · have hb : ¬Selected D P r (baseline D z):=hz
    have he : auxiliaryMate D P r havoid z=baseline D z:=dite_eq_right hz
    calc
      _=auxiliaryMate D P r havoid (baseline D z):=congrArg (auxiliaryMate D P r havoid) he
      _=baseline D (baseline D z):=dite_eq_right hb
      _=z:=by simp only [baseline,Fin.rev_rev]

 theorem auxiliaryMate_ne (D : Data X R) (P : Wick.Pairing (id : X→ X)) (r : R)
    (havoid : ∀a,(imageSetoid P D.row).r a r→ a∉D.badRows) (z : Slot D) :
    auxiliaryMate D P r havoid z≠z:=by
  intro h
  by_cases hz : Selected D P r z
  · have hh:=congrArg (original D) h
    rw [auxiliaryMate_original D P r havoid z hz] at hh
    exact P.property.2 _ hh
  · rw [auxiliaryMate,dite_eq_right hz] at h
    have hh : z.1.2.rev=z.1.2:=congrArg (fun w : Slot D=>w.1.2) h
    have hn (i : Fin 2) : i.rev≠i:=by fin_cases i <;> decide
    exact hn _ hh

noncomputable def auxiliary (D : Data X R) (P : Wick.Pairing (id : X→ X)) (r : R)
    (havoid : ∀a,(imageSetoid P D.row).r a r→ a∉D.badRows) : QuarticCycle.Pairing (GoodRow D):=
  ⟨(auxiliaryMate_involutive D P r havoid).toPerm (auxiliaryMate D P r havoid),
    auxiliaryMate_involutive D P r havoid,auxiliaryMate_ne D P r havoid⟩

 theorem auxiliary_apply (D : Data X R) (P : Wick.Pairing (id : X→ X)) (r : R)
    (havoid : ∀a,(imageSetoid P D.row).r a r→ a∉D.badRows) (z : Slot D) :
    (auxiliary D P r havoid).val z=auxiliaryMate D P r havoid z:=rfl

 theorem auxiliary_commutes (D : Data X R) (P : Wick.Pairing (id : X→ X)) (hP : Valid D P) (r : R)
    (havoid : ∀a,(imageSetoid P D.row).r a r→ a∉D.badRows) (z : Slot D) :
    (auxiliary D P r havoid).val (QuarticCycle.flip z)=
      QuarticCycle.flip ((auxiliary D P r havoid).val z):=by
  by_cases hz : Selected D P r z
  · have hf : Selected D P r (QuarticCycle.flip z):=hz
    apply original_inj D
    rw [auxiliary_apply,auxiliaryMate_original D P r havoid _ hf,original_flip,
      original_flip,auxiliary_apply,auxiliaryMate_original D P r havoid z hz]
    exact hP _ ((original_row D z).symm ▸ z.1.1.property)
  · have hf : ¬Selected D P r (QuarticCycle.flip z):=hz
    rw [auxiliary_apply,auxiliary_apply,auxiliaryMate,dite_eq_right hf,auxiliaryMate,dite_eq_right hz]
    rfl

 theorem auxiliary_no_common (D : Data X R) (P : Wick.Pairing (id : X→ X))
    (hPT : ∀x,P.val x≠D.angular.val x) (r : R)
    (havoid : ∀a,(imageSetoid P D.row).r a r→ a∉D.badRows) (z : Slot D) :
    (auxiliary D P r havoid).val z≠QuarticCycle.flip z:=by
  intro h
  by_cases hz : Selected D P r z
  · have hh:=congrArg (original D) h
    rw [auxiliary_apply,auxiliaryMate_original D P r havoid z hz,original_flip] at hh
    exact hPT _ hh
  · rw [auxiliary_apply,auxiliaryMate,dite_eq_right hz] at h
    have hh : z.1.2.rev=z.1.2:=congrArg (fun w : Slot D=>w.1.2) h
    have hn (i : Fin 2) : i.rev≠i:=by fin_cases i <;> decide
    exact hn _ hh


 theorem auxiliary_class_iff (D : Data X R) (P : Wick.Pairing (id : X→ X)) (r : R)
    (havoid : ∀a,(imageSetoid P D.row).r a r→ a∉D.badRows) (a : GoodRow D) :
    (QuarticCycle.rowSetoid (auxiliary D P r havoid)).r a
      ⟨r,havoid r ((imageSetoid P D.row).refl r)⟩ ↔ (imageSetoid P D.row).r a.val r:=by
  let A:=auxiliary D P r havoid
  let S:=QuarticCycle.rowSetoid A
  have hF : S≤ Setoid.ker (fun a : GoodRow D=>(imageSetoid P D.row).r a.val r):=by
    apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge z=>exact propext (auxiliaryMate_selected_iff D P r havoid z)
  let L : R→ Option (Quotient S):=fun b=>if h : (imageSetoid P D.row).r b r then
    some (Quotient.mk S ⟨b,havoid b h⟩) else none
  have hL (z : X) : L (D.row (P.val z))=L (D.row z):=by
    have hm : (imageSetoid P D.row).r (D.row (P.val z)) (D.row z):=
      Relation.EqvGen.rel _ _ (EdgeStep.edge z)
    by_cases hz : (imageSetoid P D.row).r (D.row z) r
    · have hp : (imageSetoid P D.row).r (D.row (P.val z)) r:=(imageSetoid P D.row).trans hm hz
      simp only [L,dite_eq_left hz,dite_eq_left hp]
      apply congrArg some
      let u:=(goodChart D).symm ⟨z,havoid _ hz⟩
      have hu : original D u=z:=original_chart_symm D _
      have hur : u.1.1.val=D.row z:=chart_symm_row D _
      have hsel : Selected D P r u:=by change (imageSetoid P D.row).r u.1.1.val r;rw [hur];exact hz
      have hmu : original D (A.val u)=P.val z:=by
        rw [auxiliary_apply,auxiliaryMate_original D P r havoid u hsel,hu]
      have hrU : u.1.1=⟨D.row z,havoid _ hz⟩:=Subtype.ext hur
      have hrM : (A.val u).1.1=⟨D.row (P.val z),havoid _ hp⟩:=
        Subtype.ext ((original_row D (A.val u)).symm.trans (congrArg D.row hmu))
      apply Quotient.sound
      have hh : S.r (A.val u).1.1 u.1.1:=Relation.EqvGen.rel _ _ (EdgeStep.edge u)
      simpa only [hrM,hrU] using hh
    · have hp : ¬(imageSetoid P D.row).r (D.row (P.val z)) r:=
        fun h=>hz ((imageSetoid P D.row).trans ((imageSetoid P D.row).symm hm) h)
      simp only [L,dite_eq_right hz,dite_eq_right hp]
  have hle : imageSetoid P D.row≤ Setoid.ker L:=by
    apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge z=>exact hL z
  constructor
  · intro ha
    have hh:=hF ha
    change (imageSetoid P D.row).r a.val r=(imageSetoid P D.row).r r r at hh
    exact hh.mpr ((imageSetoid P D.row).refl r)
  · intro ha
    have hh:=hle ha
    change L a.val=L r at hh
    simp only [L,dite_eq_left ha,dite_eq_left ((imageSetoid P D.row).refl r)] at hh
    exact Quotient.exact (Option.some.inj hh)

 theorem auxiliary_class_card (D : Data X R) (P : Wick.Pairing (id : X→ X)) (r : R)
    (havoid : ∀a,(imageSetoid P D.row).r a r→ a∉D.badRows) :
    (quotientPhysicalSupport (QuarticCycle.rowSetoid (auxiliary D P r havoid))
      (Quotient.mk _ ⟨r,havoid r ((imageSetoid P D.row).refl r)⟩)).card=
    (quotientPhysicalSupport (imageSetoid P D.row) (Quotient.mk _ r)).card:=by
  let U:=quotientPhysicalSupport (QuarticCycle.rowSetoid (auxiliary D P r havoid))
    (Quotient.mk _ ⟨r,havoid r ((imageSetoid P D.row).refl r)⟩)
  let V:=quotientPhysicalSupport (imageSetoid P D.row) (Quotient.mk _ r)
  let e : {a : GoodRow D //a∈U}≃{a : R //a∈V}:={
    toFun:=fun a=>⟨a.val.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound
      ((auxiliary_class_iff D P r havoid a.val).mp (Quotient.exact (Finset.mem_filter.mp a.property).2))⟩⟩
    invFun:=fun a=>by
      have ha : (imageSetoid P D.row).r a.val r:=Quotient.exact (Finset.mem_filter.mp a.property).2
      let b : GoodRow D:=⟨a.val,havoid _ ha⟩
      exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Quotient.sound
        ((auxiliary_class_iff D P r havoid b).mpr ha)⟩⟩
    left_inv:=by intro a;apply Subtype.ext;apply Subtype.ext;rfl
    right_inv:=by intro a;apply Subtype.ext;rfl }
  have h:=Nat.card_congr e
  simpa only [U,V,Nat.card_eq_fintype_card,Fintype.card_coe] using h

noncomputable def enteredTargets (n : ℕ) (D : Data X R) (P : Wick.Pairing (id : X→ X)) (r : R)
    (havoid : ∀a,(imageSetoid P D.row).r a r→ a∉D.badRows) : List X:=
  ((QuarticCycle.targets (n+1) (auxiliary D P r havoid)
    ⟨r,havoid r ((imageSetoid P D.row).refl r)⟩).tail).map (original D)

noncomputable def enteredBit (n : ℕ) (D : Data X R) (P : Wick.Pairing (id : X→ X)) (r : R)
    (havoid : ∀a,(imageSetoid P D.row).r a r→ a∉D.badRows) : Fin 2:=
  QuarticCycle.lastBit (n+1) (auxiliary D P r havoid)
    ⟨r,havoid r ((imageSetoid P D.row).refl r)⟩

 theorem enteredTargets_length (n : ℕ) (D : Data X R) (P : Wick.Pairing (id : X→ X)) (r : R)
    (havoid : ∀a,(imageSetoid P D.row).r a r→ a∉D.badRows) :
    (enteredTargets n D P r havoid).length=n:=by
  rw [enteredTargets,List.length_map,QuarticCycle.entered_cycle_address_length]

private theorem row_class_agreement_to {A V : Type*} (P G : Wick.Pairing (id : V→ V)) (f : V→ A) (r : A)
    (h : ∀z,(imageSetoid P f).r (f z) r→ P.val z=G.val z)
    (a : A) (ha : (imageSetoid P f).r a r) : (imageSetoid G f).r a r:=by
  let F : A→ Prop:=fun a=>(imageSetoid P f).r a r
  let S : Setoid A:={
    r:=fun a b=>(F a↔F b) ∧ (F b→(imageSetoid G f).r a b)
    iseqv:=by
      refine ⟨fun a=>⟨Iff.rfl,fun _=>(imageSetoid G f).refl a⟩,?_,?_⟩
      · intro a b hab
        exact ⟨hab.1.symm,fun ha=>(imageSetoid G f).symm (hab.2 (hab.1.mp ha))⟩
      · intro a b c hab hbc
        exact ⟨hab.1.trans hbc.1,fun hc=>(imageSetoid G f).trans
          (hab.2 (hbc.1.mpr hc)) (hbc.2 hc)⟩ }
  have hle : imageSetoid P f≤ S:=by
    apply Setoid.eqvGen_le
    intro a b hz
    cases hz with
    | edge z=>
      have hm : (imageSetoid P f).r (f (P.val z)) (f z):=
        Relation.EqvGen.rel _ _ (EdgeStep.edge z)
      refine ⟨⟨fun hu=>(imageSetoid P f).trans ((imageSetoid P f).symm hm) hu,
        fun hu=>(imageSetoid P f).trans hm hu⟩,?_⟩
      intro hz
      rw [h z hz]
      exact Relation.EqvGen.rel _ _ (EdgeStep.edge z)
  exact (hle ha).2 ((imageSetoid P f).refl r)

 theorem canonical_entered_record_ext (n : ℕ) (D : Data X R)
    (P G : Wick.Pairing (id : X→ X)) (hP : Valid D P) (hG : Valid D G)
    (hPT : ∀z,P.val z≠D.angular.val z) (hGT : ∀z,G.val z≠D.angular.val z) (r : R)
    (hPa : ∀a,(imageSetoid P D.row).r a r→ a∉D.badRows)
    (hGa : ∀a,(imageSetoid G D.row).r a r→ a∉D.badRows)
    (hPc : (quotientPhysicalSupport (imageSetoid P D.row) (Quotient.mk _ r)).card=n+2)
    (hGc : (quotientPhysicalSupport (imageSetoid G D.row) (Quotient.mk _ r)).card=n+2)
    (hentry : P.val (original D ((⟨r,hPa r ((imageSetoid P D.row).refl r)⟩,0),0))=
      G.val (original D ((⟨r,hGa r ((imageSetoid G D.row).refl r)⟩,0),0)))
    (hcode : enteredTargets n D P r hPa=enteredTargets n D G r hGa)
    (hbit : enteredBit n D P r hPa=enteredBit n D G r hGa)
    (z : X) (hz : (imageSetoid P D.row).r (D.row z) r) : P.val z=G.val z:=by
  let r0 : GoodRow D:=⟨r,hPa r ((imageSetoid P D.row).refl r)⟩
  let AP:=auxiliary D P r hPa
  let AG:=auxiliary D G r hGa
  have hcP : (quotientPhysicalSupport (QuarticCycle.rowSetoid AP) (Quotient.mk _ r0)).card=n+2:=
    (auxiliary_class_card D P r hPa).trans hPc
  have hcG : (quotientPhysicalSupport (QuarticCycle.rowSetoid AG) (Quotient.mk _ r0)).card=n+2:=
    (auxiliary_class_card D G r hGa).trans hGc
  have he : AP.val ((r0,0),0)=AG.val ((r0,0),0):=by
    apply original_inj D
    rw [auxiliary_apply,auxiliaryMate_original D P r hPa _ ((imageSetoid P D.row).refl r),
      auxiliary_apply,auxiliaryMate_original D G r hGa _ ((imageSetoid G D.row).refl r)]
    exact hentry
  have ht : (QuarticCycle.targets (n+1) AP r0).tail=(QuarticCycle.targets (n+1) AG r0).tail:=
    (List.map_injective_iff.mpr (original_inj D)) hcode
  let u:=(goodChart D).symm ⟨z,hPa _ hz⟩
  have hu : original D u=z:=original_chart_symm D _
  have hur : u.1.1.val=D.row z:=chart_symm_row D _
  have hsel : Selected D P r u:=by change (imageSetoid P D.row).r u.1.1.val r;rw [hur];exact hz
  have huc : (QuarticCycle.rowSetoid AP).r u.1.1 r0:=
    (auxiliary_class_iff D P r hPa u.1.1).mpr hsel
  have hall (w : Slot D) (hw : (QuarticCycle.rowSetoid AP).r w.1.1 r0) : AP.val w=AG.val w:=
    QuarticCycle.entered_cycle_record_ext n AP AG r0 hcP hcG
      (auxiliary_commutes D P hP r hPa) (auxiliary_commutes D G hG r hGa)
      (auxiliary_no_common D P hPT r hPa) (auxiliary_no_common D G hGT r hGa)
      he ht hbit w hw
  have hGuc : (QuarticCycle.rowSetoid AG).r u.1.1 r0:=row_class_agreement_to AP AG QuarticCycle.row r0 hall _ huc
  have hGsel : Selected D G r u:=(auxiliary_class_iff D G r hGa u.1.1).mp hGuc
  have heq:=congrArg (original D) (hall u huc)
  simpa only [AP,AG,auxiliary_apply,auxiliaryMate_original D P r hPa u hsel,
    auxiliaryMate_original D G r hGa u hGsel,hu] using heq


noncomputable def shiftData (D : Data X R) (p : QuarticRowPort) : Data X R where
  row:=D.row
  angular:=D.angular
  circle:=D.circle
  badRows:=D.badRows
  chart:=fun r hr=>(quarticRowPortShift p).trans (D.chart r hr)
  chart_flip:=by
    intro r hr u
    change (D.chart r hr (quarticRowPortShift p (quarticRowPortFlip u))).val=
      D.angular.val (D.chart r hr (quarticRowPortShift p u)).val
    rw [quarticRowPortShift_flip]
    exact D.chart_flip r hr _

 theorem shifted_original_zero (D : Data X R) (p : QuarticRowPort) (r : GoodRow D) :
    original (shiftData D p) ((r,0),0)=(D.chart r.val r.property p).val:=by
  change (D.chart r.val r.property (quarticRowPortShift p (0,0))).val=_
  rw [quarticRowPortShift_zero]

noncomputable def originalEnteredTargets (n : ℕ) (D : Data X R) (P : Wick.Pairing (id : X→ X)) (x : X)
    (havoid : ∀a,(imageSetoid P D.row).r a (D.row x)→ a∉D.badRows) : List X:=
  let p:=(D.chart (D.row x) (havoid _ ((imageSetoid P D.row).refl _))).symm ⟨x,rfl⟩
  enteredTargets n (shiftData D p) P (D.row x) havoid

noncomputable def originalEnteredBit (n : ℕ) (D : Data X R) (P : Wick.Pairing (id : X→ X)) (x : X)
    (havoid : ∀a,(imageSetoid P D.row).r a (D.row x)→ a∉D.badRows) : Fin 2:=
  let p:=(D.chart (D.row x) (havoid _ ((imageSetoid P D.row).refl _))).symm ⟨x,rfl⟩
  enteredBit n (shiftData D p) P (D.row x) havoid

 theorem originalEnteredTargets_length (n : ℕ) (D : Data X R) (P : Wick.Pairing (id : X→ X)) (x : X)
    (havoid : ∀a,(imageSetoid P D.row).r a (D.row x)→ a∉D.badRows) :
    (originalEnteredTargets n D P x havoid).length=n:=enteredTargets_length _ _ _ _ _

/-- One entered original mate and m-2 original targets plus one bit recover the whole actual row class. -/
 theorem original_entered_row_record_ext (n : ℕ) (D : Data X R)
    (P G : Wick.Pairing (id : X→ X)) (hP : Valid D P) (hG : Valid D G)
    (hPT : ∀z,P.val z≠D.angular.val z) (hGT : ∀z,G.val z≠D.angular.val z) (x : X)
    (hPa : ∀a,(imageSetoid P D.row).r a (D.row x)→ a∉D.badRows)
    (hGa : ∀a,(imageSetoid G D.row).r a (D.row x)→ a∉D.badRows)
    (hPc : (quotientPhysicalSupport (imageSetoid P D.row) (Quotient.mk _ (D.row x))).card=n+2)
    (hGc : (quotientPhysicalSupport (imageSetoid G D.row) (Quotient.mk _ (D.row x))).card=n+2)
    (hentry : P.val x=G.val x)
    (hcode : originalEnteredTargets n D P x hPa=originalEnteredTargets n D G x hGa)
    (hbit : originalEnteredBit n D P x hPa=originalEnteredBit n D G x hGa)
    (z : X) (hz : (imageSetoid P D.row).r (D.row z) (D.row x)) : P.val z=G.val z:=by
  let hr:=hPa _ ((imageSetoid P D.row).refl _)
  let p:=(D.chart (D.row x) hr).symm ⟨x,rfl⟩
  have hx : original (shiftData D p) ((⟨D.row x,hr⟩,0),0)=x:=
    (shifted_original_zero D p ⟨D.row x,hr⟩).trans
      (congrArg (fun y : {z : X //D.row z=D.row x}=>y.val)
        ((D.chart (D.row x) hr).apply_symm_apply ⟨x,rfl⟩))
  apply canonical_entered_record_ext n (shiftData D p) P G hP hG hPT hGT (D.row x)
    hPa hGa hPc hGc
  · simpa only [hx] using hentry
  · exact hcode
  · exact hbit
  · exact hz


noncomputable def originalRowClassSlots (P : Wick.Pairing (id : X→ X)) (f : X→ R) (r : R) : Finset X:=
  Finset.univ.filter (fun z=>(imageSetoid P f).r (f z) r)

 theorem original_row_component_domain_eq (P G : Wick.Pairing (id : X→ X)) (f : X→ R) (r : R)
    (h : ∀z,(imageSetoid P f).r (f z) r→ P.val z=G.val z)
    (hc : (quotientPhysicalSupport (imageSetoid P f) (Quotient.mk _ r)).card=
      (quotientPhysicalSupport (imageSetoid G f) (Quotient.mk _ r)).card) :
    originalRowClassSlots P f r=originalRowClassSlots G f r:=by
  have hs : quotientPhysicalSupport (imageSetoid P f) (Quotient.mk _ r)=
      quotientPhysicalSupport (imageSetoid G f) (Quotient.mk _ r):=by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,Quotient.sound ?_⟩
      exact row_class_agreement_to P G f r h a (Quotient.exact (Finset.mem_filter.mp ha).2)
    · exact hc.symm.le
  apply Finset.ext
  intro z
  have hz:=congrArg (fun U : Finset R=>f z∈U) hs
  simpa only [originalRowClassSlots,quotientPhysicalSupport,Finset.mem_filter,Finset.mem_univ,
    true_and,Quotient.eq,eq_iff_iff] using hz

end QuarticComponent
end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical

end

/-! ## `matching_six_anchor_budget` -/

section

/-! # Sole six-slot anchor classes are genuine exceptional classes

A class containing exactly one anchor row, with six original slots there
and four at every unanchored row, cannot be composed only of four-slot PT
cells. Hence its unique anchor must lie in the actual exceptional set
that contains all rows meeting large PT components. This pays the exact
one-anchor exceptions of the canonical initial row closure.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical
open MatchingFiber FiniteIncidence
variable {X R : Type*} [Fintype X] [Fintype R]
noncomputable local instance (s : Setoid R) : Fintype (Quotient s):=Fintype.ofFinite _

 theorem singleAnchorClasses_subset_exception_image (P T : Wick.Pairing (id : X→ X)) (f : X→ R)
    (B E : Finset R) (hE : E⊆B) (hPT : ∀z,P.val z≠T.val z) (hT : ∀z,f (T.val z)=f z)
    (hlarge : ∀z,z∈largePairSlots P T→ f z∈E)
    (hsix : ∀r∈B,r∉E→ Nat.card {z : X //f z=r}=6)
    (hfour : ∀r,r∉B→ Nat.card {z : X //f z=r}=4) :
    singleAnchorClasses (imageSetoid P f) B⊆E.image (Quotient.mk (imageSetoid P f)):=by
  intro C hC
  have hcard:=(Finset.mem_filter.mp hC).2
  obtain ⟨r,hr⟩:=Finset.card_eq_one.mp hcard
  have hrmem : r∈B.filter (fun a=>Quotient.mk (imageSetoid P f) a=C):=by
    rw [hr]
    exact Finset.mem_singleton_self _
  have hrB:=(Finset.mem_filter.mp hrmem).1
  have hrC:=(Finset.mem_filter.mp hrmem).2
  have huniq (a : R) (haB : a∈B) (haC : Quotient.mk (imageSetoid P f) a=C) : a=r:=by
    have hmem : a∈B.filter (fun a=>Quotient.mk (imageSetoid P f) a=C):=
      Finset.mem_filter.mpr ⟨haB,haC⟩
    rw [hr] at hmem
    exact Finset.mem_singleton.mp hmem
  have hrE : r∈E:=by
    by_contra hn
    have hdegree (a : R) (ha : (imageSetoid P f).r a r) :
        Nat.card {z : X //f z=a}=if a=r then 6 else 4:=by
      by_cases he : a=r
      · subst a
        rw [ite_eq_left rfl]
        exact hsix r hrB hn
      · rw [ite_eq_right he]
        apply hfour
        intro haB
        exact he (huniq a haB ((Quotient.sound ha).trans hrC))
    obtain ⟨z,hzr,hzlarge⟩:=single_six_row_forces_large_component P T f hPT hT r hdegree
    have hzE:=hlarge z hzlarge
    have he : f z=r:=huniq _ (hE hzE) ((Quotient.sound hzr).trans hrC)
    exact hn (he ▸ hzE)
  exact Finset.mem_image.mpr ⟨r,hrE,hrC⟩

 theorem singleAnchorClasses_card_le_exception (P T : Wick.Pairing (id : X→ X)) (f : X→ R)
    (B E : Finset R) (hE : E⊆B) (hPT : ∀z,P.val z≠T.val z) (hT : ∀z,f (T.val z)=f z)
    (hlarge : ∀z,z∈largePairSlots P T→ f z∈E)
    (hsix : ∀r∈B,r∉E→ Nat.card {z : X //f z=r}=6)
    (hfour : ∀r,r∉B→ Nat.card {z : X //f z=r}=4) :
    (singleAnchorClasses (imageSetoid P f) B).card≤ E.card:=
  (Finset.card_le_card (singleAnchorClasses_subset_exception_image P T f B E hE hPT hT hlarge hsix hfour)).trans
    (Finset.card_image_le)

 theorem initial_closeRows_word_le_continuation_exception (D : Data X R)
    (P : Wick.Pairing (id : X→ X)) (E : Finset R) (hE : E⊆D.badRows)
    (hPT : ∀z,P.val z≠D.angular.val z) (hT : ∀z,D.row (D.angular.val z)=D.row z)
    (hlarge : ∀z,z∈largePairSlots P D.angular→ D.row z∈E)
    (hsix : ∀r∈D.badRows,r∉E→ Nat.card {z : X //D.row z=r}=6) :
    (closeRows D (Fintype.card X) P (initial P (anchors D))
      (initial_contains P _) (initial_mateClosed P _)).2.length≤
      quotientContinuationCost (imageSetoid P D.row)+E.card:=by
  apply (initial_closeRows_word_le_continuation D P).trans
  apply Nat.add_le_add_left
  apply singleAnchorClasses_card_le_exception P D.angular D.row D.badRows E hE hPT hT hlarge hsix
  intro r hr
  exact (Nat.card_congr (D.chart r hr).symm).trans (by
    rw [Nat.card_prod,Nat.card_fin])

end Canonical
end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots

end

/-! ## `matching_whole_component_recovery` -/

section

/-! # Canonical alternating recovery by entire genuine row and circle classes

The initial known domain contains the actual anchor-containing row classes.
A row packet then recovers a whole unanchored quartic generated class, with
one original target per continuation and one final bit. A circle packet
recovers its entire actual two-slot circle class. Queue kinds are selected
by the known original domain, so the four record queues carry no independent
interleaving choices. Singleton row classes are excluded only by an explicit
low-level support property, later supplied by genuine singleton normalization.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical.WholeComponent
open MatchingFiber FiniteIncidence QuarticComponent
variable {X R : Type*} [Fintype X] [Fintype R]

noncomputable def rowSize (D : Data X R) (P : Wick.Pairing (id : X→ X)) (x : X) : ℕ:=
  (quotientPhysicalSupport (imageSetoid P D.row) (Quotient.mk _ (D.row x))).card

def Supported (D : Data X R) (P : Wick.Pairing (id : X→ X)) : Prop:=
  ∀r,2 ≤ (quotientPhysicalSupport (imageSetoid P D.row) (Quotient.mk _ r)).card

noncomputable def rowClassUpdate (D : Data X R) (P : Wick.Pairing (id : X→ X))
    (K : Finset X) (x : X) : Finset X:=K∪originalRowClassSlots P D.row (D.row x)

 theorem rowClassUpdate_mateClosed (D : Data X R) (P : Wick.Pairing (id : X→ X))
    (K : Finset X) (hK : MateClosed P K) (x : X) : MateClosed P (rowClassUpdate D P K x):=by
  intro z hz
  rcases Finset.mem_union.mp hz with hz|hz
  · exact Finset.mem_union_left _ (hK z hz)
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    exact (imageSetoid P D.row).trans
      (Relation.EqvGen.rel _ _ (EdgeStep.edge z)) (Finset.mem_filter.mp hz).2

 theorem rowClassUpdate_card_gt (D : Data X R) (P : Wick.Pairing (id : X→ X))
    (K : Finset X) (x y : X) (hy : y∉K) (hxy : D.row x=D.row y) :
    K.card<(rowClassUpdate D P K x).card:=by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.subset_union_left,?_⟩
  intro he
  apply hy
  rw [he]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hxy]⟩)

private theorem frontier_avoid (D : Data X R) (P : Wick.Pairing (id : X→ X))
    (K : Finset X) (hK : anchoredRowDomain D P⊆K) (x y : X) (hy : y∉K)
    (hr : D.row x=D.row y) : ∀a,(imageSetoid P D.row).r a (D.row x)→ a∉D.badRows:=by
  intro a ha
  apply unseen_row_class_avoids_bad D P K hK y hy a
  simpa only [hr] using ha

inductive Packet (X : Type*) where
  | row (continuation : ℕ) (targets : List X) (bit : Fin 2)
  | circle (continuation : ℕ) (targets : List X)
  deriving DecidableEq

def rowControls : List (Packet X)→ List (ℕ×Fin 2)
  | []=>[]
  | Packet.row n _ b::L=>(n,b)::rowControls L
  | Packet.circle _ _::L=>rowControls L

def rowTargets : List (Packet X)→ List X
  | []=>[]
  | Packet.row _ xs _::L=>xs++rowTargets L
  | Packet.circle _ _::L=>rowTargets L

def circleLengths : List (Packet X)→ List ℕ
  | []=>[]
  | Packet.row _ _ _::L=>circleLengths L
  | Packet.circle n _::L=>n::circleLengths L

def circleTargets : List (Packet X)→ List X
  | []=>[]
  | Packet.row _ _ _::L=>circleTargets L
  | Packet.circle _ xs::L=>xs++circleTargets L

def record (L : List (Packet X)) : List (ℕ×Fin 2)×(List X×(List ℕ×List X)):=
  (rowControls L,(rowTargets L,(circleLengths L,circleTargets L)))

omit [Fintype X] in
private theorem record_row_cons_eq {n m : ℕ} {a b : Fin 2} {xs ys : List X} {L M : List (Packet X)}
    (hxs : xs.length=n) (hys : ys.length=m)
    (h : record (Packet.row n xs a::L)=record (Packet.row m ys b::M)) :
    Packet.row n xs a=Packet.row m ys b ∧ record L=record M:=by
  change ((n,a)::rowControls L,(xs++rowTargets L,(circleLengths L,circleTargets L)))=
    ((m,b)::rowControls M,(ys++rowTargets M,(circleLengths M,circleTargets M))) at h
  have hc:=List.cons.inj (congrArg Prod.fst h)
  have hn:=congrArg Prod.fst hc.1
  have hb:=congrArg Prod.snd hc.1
  have ht:=List.append_inj (congrArg (fun z : List (ℕ×Fin 2)×(List X×(List ℕ×List X))=>z.2.1) h)
    (hxs.trans (hn.trans hys.symm))
  have hr:=congrArg (fun z : List (ℕ×Fin 2)×(List X×(List ℕ×List X))=>z.2.2) h
  refine ⟨?_,Prod.ext hc.2 (Prod.ext ht.2 hr)⟩
  cases hn
  cases ht.1
  cases hb
  rfl

omit [Fintype X] in
private theorem record_circle_cons_eq {n m : ℕ} {xs ys : List X} {L M : List (Packet X)}
    (hxs : xs.length=n) (hys : ys.length=m)
    (h : record (Packet.circle n xs::L)=record (Packet.circle m ys::M)) :
    Packet.circle n xs=Packet.circle m ys ∧ record L=record M:=by
  change (rowControls L,(rowTargets L,(n::circleLengths L,xs++circleTargets L)))=
    (rowControls M,(rowTargets M,(m::circleLengths M,ys++circleTargets M))) at h
  have hn:=List.cons.inj (congrArg (fun z : List (ℕ×Fin 2)×(List X×(List ℕ×List X))=>z.2.2.1) h)
  have ht:=List.append_inj (congrArg (fun z : List (ℕ×Fin 2)×(List X×(List ℕ×List X))=>z.2.2.2) h)
    (hxs.trans (hn.1.trans hys.symm))
  have hr:=congrArg (fun z : List (ℕ×Fin 2)×(List X×(List ℕ×List X))=>z.1) h
  have ha:=congrArg (fun z : List (ℕ×Fin 2)×(List X×(List ℕ×List X))=>z.2.1) h
  exact ⟨congrArg₂ Packet.circle hn.1 ht.1,Prod.ext hr (Prod.ext ha (Prod.ext hn.2 ht.2))⟩

noncomputable def encode (D : Data X R) (hD : Covered D) :
    (fuel : ℕ)→(P : Wick.Pairing (id : X→ X))→(K : Finset X)→
    (anchors D⊆K)→(anchoredRowDomain D P⊆K)→ MateClosed P K→ List (Packet X)
  | 0,_,_,_,_,_=>[]
  | fuel+1,P,K,hA,hAP,hclose=>
    if hK : K=Finset.univ then [] else
    let xy:=frontier D hD K hA hK
    let hp:=frontier_spec D hD K hA hK
    if hr : D.row xy.1=D.row xy.2 then
      let ha:=frontier_avoid D P K hAP xy.1 xy.2 hp.2.1 hr
      Packet.row (rowSize D P xy.1-2)
        (originalEnteredTargets (rowSize D P xy.1-2) D P xy.1 ha)
        (originalEnteredBit (rowSize D P xy.1-2) D P xy.1 ha)::
        encode D hD fuel P (rowClassUpdate D P K xy.1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (rowClassUpdate_mateClosed D P K hclose xy.1)
    else
      Packet.circle (circleSize P D.circle xy.1-2)
        (originalCircleTargets (circleSize P D.circle xy.1-2) P D.circle xy.1)::
        encode D hD fuel P (circleUpdate P D.circle K xy.1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (circleUpdate_mateClosed P D.circle K hclose xy.1)

 theorem encode_recovery (D : Data X R) (hD : Covered D) (fuel : ℕ)
    (P G : Wick.Pairing (id : X→ X)) (hP : Valid D P) (hG : Valid D G)
    (hPT : ∀z,P.val z≠D.angular.val z) (hGT : ∀z,G.val z≠D.angular.val z)
    (hPS : Supported D P) (hGS : Supported D G)
    (K : Finset X) (hA : anchors D⊆K) (hAP : anchoredRowDomain D P⊆K)
    (hAG : anchoredRowDomain D G⊆K) (hKP : MateClosed P K) (hKG : MateClosed G K)
    (hcap : Fintype.card X≤ K.card+fuel) (hknown : ∀z∈K,P.val z=G.val z)
    (hcode : record (encode D hD fuel P K hA hAP hKP)=record (encode D hD fuel G K hA hAG hKG)) : P=G:=by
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
    by_cases hr : D.row (frontier D hD K hA hKU).1=D.row (frontier D hD K hA hKU).2
    · let haP:=frontier_avoid D P K hAP (frontier D hD K hA hKU).1
        (frontier D hD K hA hKU).2 hp.2.1 hr
      let haG:=frontier_avoid D G K hAG (frontier D hD K hA hKU).1
        (frontier D hD K hA hKU).2 hp.2.1 hr
      have hsP:=hPS (D.row (frontier D hD K hA hKU).1)
      have hsG:=hGS (D.row (frontier D hD K hA hKU).1)
      change 2 ≤ rowSize D P (frontier D hD K hA hKU).1 at hsP
      change 2 ≤ rowSize D G (frontier D hD K hA hKU).1 at hsG
      have hh:=hcode
      simp only [encode,dite_eq_right hKU,dite_eq_left hr] at hh
      have hh:=record_row_cons_eq (originalEnteredTargets_length _ _ _ _ _)
        (originalEnteredTargets_length _ _ _ _ _) hh
      have hc:=Packet.row.inj hh.1
      have hs : rowSize D P (frontier D hD K hA hKU).1=rowSize D G (frontier D hD K hA hKU).1:=by omega
      have hPc : rowSize D P (frontier D hD K hA hKU).1=(rowSize D P (frontier D hD K hA hKU).1-2)+2:=by omega
      have hGc : rowSize D G (frontier D hD K hA hKU).1=(rowSize D P (frontier D hD K hA hKU).1-2)+2:=by omega
      have ht : originalEnteredTargets (rowSize D P (frontier D hD K hA hKU).1-2) D P
          (frontier D hD K hA hKU).1 haP=
        originalEnteredTargets (rowSize D P (frontier D hD K hA hKU).1-2) D G
          (frontier D hD K hA hKU).1 haG:=by simpa only [hs] using hc.2.1
      have hb : originalEnteredBit (rowSize D P (frontier D hD K hA hKU).1-2) D P
          (frontier D hD K hA hKU).1 haP=
        originalEnteredBit (rowSize D P (frontier D hD K hA hKU).1-2) D G
          (frontier D hD K hA hKU).1 haG:=by simpa only [hs] using hc.2.2
      have hall : ∀z,(imageSetoid P D.row).r (D.row z) (D.row (frontier D hD K hA hKU).1)→ P.val z=G.val z:=
        original_entered_row_record_ext _ D P G hP hG hPT hGT _ haP haG hPc hGc
          (hknown _ hp.1) ht hb
      have hdom:=original_row_component_domain_eq P G D.row (D.row (frontier D hD K hA hKU).1) hall hs
      have hupdate : rowClassUpdate D P K (frontier D hD K hA hKU).1=
          rowClassUpdate D G K (frontier D hD K hA hKU).1:=congrArg (fun U=>K∪U) hdom
      have hm : ∀z∈rowClassUpdate D P K (frontier D hD K hA hKU).1,P.val z=G.val z:=by
        intro z hz
        rcases Finset.mem_union.mp hz with hz|hz
        · exact hknown z hz
        · exact hall z (Finset.mem_filter.mp hz).2
      have hKG' : MateClosed G (rowClassUpdate D P K (frontier D hD K hA hKU).1):=by
        rw [hupdate]
        exact rowClassUpdate_mateClosed D G K hKG _
      have hcap' : Fintype.card X≤(rowClassUpdate D P K (frontier D hD K hA hKU).1).card+fuel:=by
        have hlt:=rowClassUpdate_card_gt D P K _ _ hp.2.1 hr
        omega
      have htail : record (encode D hD fuel P (rowClassUpdate D P K (frontier D hD K hA hKU).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (rowClassUpdate_mateClosed D P K hKP _))=
        record (encode D hD fuel G (rowClassUpdate D P K (frontier D hD K hA hKU).1)
          (hA.trans Finset.subset_union_left) (hAG.trans Finset.subset_union_left) hKG'):=by
        simpa only [hupdate] using hh.2
      exact ih _ _ (hAP.trans Finset.subset_union_left) (hAG.trans Finset.subset_union_left)
        (rowClassUpdate_mateClosed D P K hKP _) hKG' hcap' hm htail
    · have hq : (frontier D hD K hA hKU).2=D.circle.val (frontier D hD K hA hKU).1:=hp.2.2.resolve_left hr
      have hqp : D.circle.val (frontier D hD K hA hKU).1∉K:=hq ▸ hp.2.1
      have hsP:=circleSize_ge_two_of_frontier P D.circle K hKP _ hp.1 hqp
      have hsG:=circleSize_ge_two_of_frontier G D.circle K hKG _ hp.1 hqp
      have hh:=hcode
      simp only [encode,dite_eq_right hKU,dite_eq_right hr] at hh
      have hh:=record_circle_cons_eq (originalCircleTargets_length _ _ _ _)
        (originalCircleTargets_length _ _ _ _) hh
      have hc:=Packet.circle.inj hh.1
      have hs : circleSize P D.circle (frontier D hD K hA hKU).1=circleSize G D.circle (frontier D hD K hA hKU).1:=by omega
      have hPc : circleSize P D.circle (frontier D hD K hA hKU).1=(circleSize P D.circle (frontier D hD K hA hKU).1-2)+2:=by omega
      have hGc : circleSize G D.circle (frontier D hD K hA hKU).1=(circleSize P D.circle (frontier D hD K hA hKU).1-2)+2:=by omega
      have ht : originalCircleTargets (circleSize P D.circle (frontier D hD K hA hKU).1-2) P D.circle
          (frontier D hD K hA hKU).1=
        originalCircleTargets (circleSize P D.circle (frontier D hD K hA hKU).1-2) G D.circle
          (frontier D hD K hA hKU).1:=by simpa only [hs] using hc.2
      have hall : ∀z,(pairSetoid P D.circle).r z (frontier D hD K hA hKU).1→ P.val z=G.val z:=
        original_circle_record_ext _ P G D.circle _ hPc hGc (hknown _ hp.1) ht
      have hupdate:=original_circle_update_eq P G D.circle (frontier D hD K hA hKU).1 K hall
      have hm : ∀z∈circleUpdate P D.circle K (frontier D hD K hA hKU).1,P.val z=G.val z:=by
        intro z hz
        rcases Finset.mem_union.mp hz with hz|hz
        · exact hknown z hz
        · exact hall z (Finset.mem_filter.mp hz).2
      have hKG' : MateClosed G (circleUpdate P D.circle K (frontier D hD K hA hKU).1):=by
        rw [hupdate]
        exact circleUpdate_mateClosed G D.circle K hKG _
      have hcap' : Fintype.card X≤(circleUpdate P D.circle K (frontier D hD K hA hKU).1).card+fuel:=by
        have hlt:=circleUpdate_card_gt P D.circle K (frontier D hD K hA hKU).1 hqp
        omega
      have htail : record (encode D hD fuel P (circleUpdate P D.circle K (frontier D hD K hA hKU).1)
          (hA.trans Finset.subset_union_left) (hAP.trans Finset.subset_union_left)
          (circleUpdate_mateClosed P D.circle K hKP _))=
        record (encode D hD fuel G (circleUpdate P D.circle K (frontier D hD K hA hKU).1)
          (hA.trans Finset.subset_union_left) (hAG.trans Finset.subset_union_left) hKG'):=by
        simpa only [hupdate] using hh.2
      exact ih _ _ (hAP.trans Finset.subset_union_left) (hAG.trans Finset.subset_union_left)
        (circleUpdate_mateClosed P D.circle K hKP _) hKG' hcap' hm htail

end WholeComponent
end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical

end
