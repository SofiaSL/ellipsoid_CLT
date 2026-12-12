import graph.quartic.row_cycle_splice
import graph.finite.quotient.boundary_merge
import graph.matching.fiber_uncut_row_label

/-!
# Row cycle

This module collects the following parts, each in its own section:

- `row_cycle_splice_class`: An entered-row splice removes exactly that row from its true class
- `row_cycle_recovery`: Original quartic cycle recovery with one address per continuation
-/

/-! ## `row_cycle_splice_class` -/

section

/-! # An entered-row splice removes exactly that row from its true class

All class statements are for the original mate-generated row quotient.
The conjugation isolates the entered row and preserves the exact class
of every retained physical row, with no component or coverage premise.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.QuarticCycle
open MatchingFiber FiniteIncidence
variable {R : Type*}

abbrev row (z : Slot R) : R:=z.1.1
abbrev rowSetoid (P : Pairing R) : Setoid R:=imageSetoid P row

noncomputable def collapse (r s a : R) : R:=if a=s then r else a

 theorem angleSwap_collapse_row (r s : R) (hrs : r≠s) (e : Fin 2) (z : Slot R) :
    collapse r s (row (angleSwap (r,0) (s,e.rev) z))=collapse r s (row z):=by
  have h : (fun a : R×Fin 2=>collapse r s a.1) (s,e.rev)=
      (fun a : R×Fin 2=>collapse r s a.1) (r,0):=by simp only [collapse,ite_true,ite_eq_right hrs]
  exact Equiv.apply_swap_eq_self (v:=fun a : R×Fin 2=>collapse r s a.1) h.symm z.1

 theorem splice_row_test (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) (hc : ∀z,P.val (flip z)=flip (P.val z))
    (z : Slot R) :
    (row ((conjugate P (r,0) (s,e.rev)).val z)=s)=(row z=s):=by
  let Q:=conjugate P (r,0) (s,e.rev)
  apply propext
  constructor
  · intro h
    have hh:=splice_deleted_row_closed P r s hrs e u hseed hc (Q.val z) h
    change row (Q.val (Q.val z))=s at hh
    rw [Q.property.1] at hh
    exact hh
  · exact splice_deleted_row_closed P r s hrs e u hseed hc z

 theorem splice_row_setoid_preserves_test (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) (hc : ∀z,P.val (flip z)=flip (P.val z)) :
    rowSetoid (conjugate P (r,0) (s,e.rev))≤ Setoid.ker (fun a : R=>a=s):=by
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | edge z=>exact splice_row_test P r s hrs e u hseed hc z

 theorem splice_row_setoid_le_original (P : Pairing R) (r s : R) (_hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) :
    rowSetoid (conjugate P (r,0) (s,e.rev))≤ rowSetoid P:=by
  let L:=fun a : R=>Quotient.mk (rowSetoid P) a
  have hsr : L s=L r:=by
    have h : L (row (P.val ((r,0),0)))=L (row ((r,0),0)):=
      Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge _))
    simpa only [hseed,row] using h
  have hS (z : Slot R) : L (row (angleSwap (r,0) (s,e.rev) z))=L (row z):=by
    have hh : (fun a : R×Fin 2=>L a.1) (r,0)=(fun a : R×Fin 2=>L a.1) (s,e.rev):=hsr.symm
    exact Equiv.apply_swap_eq_self (v:=fun a : R×Fin 2=>L a.1) hh z.1
  have hP (z : Slot R) : L (row (P.val z))=L (row z):=
    Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge z))
  have hQ (z : Slot R) : L (row ((conjugate P (r,0) (s,e.rev)).val z))=L (row z):=by
    rw [conjugate_apply]
    exact (hS _).trans ((hP _).trans (hS _))
  have hle : rowSetoid (conjugate P (r,0) (s,e.rev))≤ Setoid.ker L:=by
    apply Setoid.eqvGen_le
    intro x y hxy
    cases hxy with
    | edge z=>exact hQ z
  intro a b h
  exact Quotient.exact (hle h)

 theorem original_row_setoid_le_collapsed_splice (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) (hc : ∀z,P.val (flip z)=flip (P.val z)) :
    rowSetoid P≤ Setoid.ker (fun a : R=>Quotient.mk
      (rowSetoid (conjugate P (r,0) (s,e.rev))) (collapse r s a)):=by
  let Q:=conjugate P (r,0) (s,e.rev)
  let L:=fun a : R=>Quotient.mk (rowSetoid Q) a
  have hQ (z : Slot R) : L (collapse r s (row (Q.val z)))=L (collapse r s (row z)):=by
    by_cases hz : row z=s
    · have hq : row (Q.val z)=s:=splice_deleted_row_closed P r s hrs e u hseed hc z hz
      simp only [hq,hz,collapse,ite_true]
    · have hq : row (Q.val z)≠s:=by
        have hh:=splice_row_test P r s hrs e u hseed hc z
        exact fun h=>hz (hh.mp h)
      simp only [collapse,ite_eq_right hz,ite_eq_right hq]
      exact Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge z))
  have hS (z : Slot R) : L (collapse r s (row (angleSwap (r,0) (s,e.rev) z)))=
      L (collapse r s (row z)):=congrArg L (angleSwap_collapse_row r s hrs e z)
  have hP (z : Slot R) : L (collapse r s (row (P.val z)))=L (collapse r s (row z)):=by
    have he : P.val z=angleSwap (r,0) (s,e.rev) (Q.val (angleSwap (r,0) (s,e.rev) z)):=by
      exact (congrArg (fun A : Pairing R=>A.val z) (conjugate_twice P (r,0) (s,e.rev))).symm
    rw [he]
    exact (hS _).trans ((hQ _).trans (hS _))
  apply Setoid.eqvGen_le
  intro a b h
  cases h with
  | edge z=>exact hP z

 theorem splice_class_iff (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) (hc : ∀z,P.val (flip z)=flip (P.val z)) (a : R) :
    (rowSetoid P).r a r ↔ a=s ∨ (rowSetoid (conjugate P (r,0) (s,e.rev))).r a r:=by
  constructor
  · intro h
    by_cases ha : a=s
    · exact Or.inl ha
    · right
      have hh:=original_row_setoid_le_collapsed_splice P r s hrs e u hseed hc h
      change Quotient.mk _ (collapse r s a)=Quotient.mk _ (collapse r s r) at hh
      simp only [collapse,ite_eq_right ha,ite_eq_right hrs] at hh
      exact Quotient.exact hh
  · rintro (rfl|h)
    · have hh : (rowSetoid P).r (row (P.val ((r,0),0))) (row ((r,0),0)):=
        Relation.EqvGen.rel _ _ (EdgeStep.edge _)
      simpa only [hseed,row] using hh
    · exact splice_row_setoid_le_original P r s hrs e u hseed h

 theorem splice_new_class_excludes_deleted (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) (hc : ∀z,P.val (flip z)=flip (P.val z)) :
    ¬(rowSetoid (conjugate P (r,0) (s,e.rev))).r s r:=by
  intro h
  have hh:=splice_row_setoid_preserves_test P r s hrs e u hseed hc h
  change (s=s)=(r=s) at hh
  exact hrs (hh.mp rfl)

 theorem splice_class_card [Fintype R] (P : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hseed : P.val ((r,0),0)=((s,e),u)) (hc : ∀z,P.val (flip z)=flip (P.val z)) :
    (quotientPhysicalSupport (rowSetoid P) (Quotient.mk _ r)).card=
      (quotientPhysicalSupport (rowSetoid (conjugate P (r,0) (s,e.rev))) (Quotient.mk _ r)).card+1:=by
  classical
  have hs : s∉quotientPhysicalSupport (rowSetoid (conjugate P (r,0) (s,e.rev))) (Quotient.mk _ r):=by
    intro h
    exact splice_new_class_excludes_deleted P r s hrs e u hseed hc (Quotient.exact (Finset.mem_filter.mp h).2)
  have he : quotientPhysicalSupport (rowSetoid P) (Quotient.mk _ r)=
      insert s (quotientPhysicalSupport (rowSetoid (conjugate P (r,0) (s,e.rev))) (Quotient.mk _ r)):=by
    ext a
    simp only [quotientPhysicalSupport,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    rw [show (Quotient.mk (rowSetoid P) a=Quotient.mk _ r)↔(rowSetoid P).r a r from
      ⟨Quotient.exact,Quotient.sound⟩]
    rw [show (Quotient.mk (rowSetoid (conjugate P (r,0) (s,e.rev))) a=Quotient.mk _ r)↔
      (rowSetoid (conjugate P (r,0) (s,e.rev))).r a r from ⟨Quotient.exact,Quotient.sound⟩]
    exact splice_class_iff P r s hrs e u hseed hc a
  rw [he,Finset.card_insert_of_notMem hs]

end QuarticCycle
end EllipsoidFitting.Graph.MatchingEdges

end

/-! ## `row_cycle_recovery` -/

section

/-! # Original quartic cycle recovery with one address per continuation

At each step the actual entered row is isolated by the literal angular
swap. Its mate-generated class loses exactly one row. After m-1 steps
the surviving row is a singleton class whose one port bit determines its
matching. The successive original entered slots and that final bit recover
all original mates in the entire starting class. A supplied first mate
therefore leaves only m-2 physical-row addresses, two bits per address,
and one final bit; at m=2 exactly the final bit remains.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.QuarticCycle
variable {R : Type*} [Fintype R]

noncomputable def targets : ℕ→ Pairing R→ R→ List (Slot R)
  | 0,_,_=>[]
  | n+1,P,r=>let y:=P.val ((r,0),0)
    y::targets n (conjugate P (r,0) (y.1.1,y.1.2.rev)) r

noncomputable def remainder : ℕ→ Pairing R→ R→ Pairing R
  | 0,P,_=>P
  | n+1,P,r=>let y:=P.val ((r,0),0)
    remainder n (conjugate P (r,0) (y.1.1,y.1.2.rev)) r

omit [Fintype R] in
noncomputable def lastBit (n : ℕ) (P : Pairing R) (r : R) : Fin 2:=
  ((remainder n P r).val ((r,0),0)).2

 omit [Fintype R] in
 theorem targets_length (n : ℕ) (P : Pairing R) (r : R) : (targets n P r).length=n:=by
  induction n generalizing P with
  | zero=>rfl
  | succ n ih=>simp only [targets,List.length_cons,ih]

omit [Fintype R] in
private theorem internal_seed_form (P : Pairing R) (r : R)
    (hn : ∀z,P.val z≠flip z) (hself : row (P.val ((r,0),0))=r) :
    P.val ((r,0),0)=((r,1),(P.val ((r,0),0)).2):=by
  have ha : (P.val ((r,0),0)).1.2=1:=by
    have hh : (P.val ((r,0),0)).1.2≠0:=by
      intro h
      have hpoint : P.val ((r,0),0)=((r,0),(P.val ((r,0),0)).2):=
        Prod.ext (Prod.ext hself h) rfl
      generalize hu : (P.val ((r,0),0)).2=u at hpoint
      fin_cases u
      · exact P.property.2 ((r,0),0) hpoint
      · exact hn ((r,0),0) hpoint
    have htwo (a : Fin 2) (ha : a≠0) : a=1:=by
      fin_cases a
      · exact False.elim (ha rfl)
      · rfl
    exact htwo _ hh
  exact Prod.ext (Prod.ext hself ha) rfl

omit [Fintype R] in
private theorem row_four_points (r : R) (u : Fin 2) (z : Slot R) (hz : row z=r) :
    z=((r,0),0) ∨ z=flip ((r,0),0) ∨ z=((r,1),u) ∨ z=flip ((r,1),u):=by
  rcases z with ⟨⟨a,e⟩,v⟩
  change a=r at hz
  subst a
  fin_cases u <;> fin_cases e <;> fin_cases v <;> simp [flip]

omit [Fintype R] in
private theorem internal_seed_closed (P : Pairing R) (r : R)
    (hc : ∀z,P.val (flip z)=flip (P.val z)) (hn : ∀z,P.val z≠flip z)
    (hself : row (P.val ((r,0),0))=r) (z : Slot R) (hz : row z=r) : row (P.val z)=r:=by
  let u:=(P.val ((r,0),0)).2
  have hp : P.val ((r,0),0)=((r,1),u):=internal_seed_form P r hn hself
  have hpi : P.val ((r,1),u)=((r,0),0):=(congrArg P.val hp).symm.trans (P.property.1 _)
  have hs : z=((r,0),0) ∨ z=flip ((r,0),0) ∨ z=((r,1),u) ∨ z=flip ((r,1),u):=
    row_four_points r u z hz
  rcases hs with rfl|rfl|rfl|rfl
  · rw [hp]
  · rw [hc,hp];rfl
  · rw [hpi]
  · rw [hc,hpi];rfl

 theorem internal_seed_class_card_one (P : Pairing R) (r : R)
    (hc : ∀z,P.val (flip z)=flip (P.val z)) (hn : ∀z,P.val z≠flip z)
    (hself : row (P.val ((r,0),0))=r) :
    (quotientPhysicalSupport (rowSetoid P) (Quotient.mk _ r)).card=1:=by
  have htest (z : Slot R) : (row (P.val z)=r)=(row z=r):=by
    apply propext
    constructor
    · intro h
      have hh:=internal_seed_closed P r hc hn hself (P.val z) h
      simpa only [P.property.1] using hh
    · exact internal_seed_closed P r hc hn hself z
  have hle : rowSetoid P≤ Setoid.ker (fun a : R=>a=r):=by
    apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge z=>exact htest z
  apply Finset.card_eq_one.mpr
  refine ⟨r,?_⟩
  ext a
  simp only [quotientPhysicalSupport,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · intro h
    have hh:=hle (Quotient.exact h)
    change (a=r)=(r=r) at hh
    exact hh.mpr rfl
  · rintro rfl
    rfl

private theorem class_card_one_self (P : Pairing R) (r : R)
    (hcard : (quotientPhysicalSupport (rowSetoid P) (Quotient.mk _ r)).card=1)
    (z : Slot R) (hz : row z=r) : row (P.val z)=r:=by
  apply (quotientPhysicalSupport_card_one_iff (rowSetoid P) r).mp hcard
  have hh : (rowSetoid P).r (row (P.val z)) (row z):=
    Relation.EqvGen.rel _ _ (FiniteIncidence.EdgeStep.edge z)
  simpa only [hz] using hh

 theorem singleton_class_bit_ext (P G : Pairing R) (r : R)
    (hP : (quotientPhysicalSupport (rowSetoid P) (Quotient.mk _ r)).card=1)
    (hG : (quotientPhysicalSupport (rowSetoid G) (Quotient.mk _ r)).card=1)
    (hcP : ∀z,P.val (flip z)=flip (P.val z)) (hcG : ∀z,G.val (flip z)=flip (G.val z))
    (hnP : ∀z,P.val z≠flip z) (hnG : ∀z,G.val z≠flip z)
    (hbit : (P.val ((r,0),0)).2=(G.val ((r,0),0)).2)
    (z : Slot R) (hz : row z=r) : P.val z=G.val z:=by
  let u:=(P.val ((r,0),0)).2
  have hp : P.val ((r,0),0)=((r,1),u):=
    internal_seed_form P r hnP (class_card_one_self P r hP _ rfl)
  have hg : G.val ((r,0),0)=((r,1),u):=
    (internal_seed_form G r hnG (class_card_one_self G r hG _ rfl)).trans (congrArg (fun v=>((r,1),v)) hbit.symm)
  have hpi : P.val ((r,1),u)=((r,0),0):=(congrArg P.val hp).symm.trans (P.property.1 _)
  have hgi : G.val ((r,1),u)=((r,0),0):=(congrArg G.val hg).symm.trans (G.property.1 _)
  have hs : z=((r,0),0) ∨ z=flip ((r,0),0) ∨ z=((r,1),u) ∨ z=flip ((r,1),u):=
    row_four_points r u z hz
  rcases hs with rfl|rfl|rfl|rfl
  · exact hp.trans hg.symm
  · rw [hcP,hcG,hp,hg]
  · exact hpi.trans hgi.symm
  · rw [hcP,hcG,hpi,hgi]

omit [Fintype R] in
private theorem splice_deleted_row_maps_equal (P G : Pairing R) (r s : R) (hrs : r≠s) (e u : Fin 2)
    (hp : P.val ((r,0),0)=((s,e),u)) (hg : G.val ((r,0),0)=((s,e),u))
    (hcP : ∀z,P.val (flip z)=flip (P.val z)) (hcG : ∀z,G.val (flip z)=flip (G.val z))
    (z : Slot R) (hz : row z=s) :
    (conjugate P (r,0) (s,e.rev)).val z=(conjugate G (r,0) (s,e.rev)).val z:=by
  have hs : z=((s,e),u) ∨ z=flip ((s,e),u) ∨ z=((s,e.rev),0) ∨ z=flip ((s,e.rev),0):=by
    rcases z with ⟨⟨a,e'⟩,v⟩
    change a=s at hz
    subst a
    fin_cases e <;> fin_cases u <;> fin_cases e' <;> fin_cases v <;> simp [flip]
  rcases hs with rfl|rfl|rfl|rfl
  · rw [splice_entered P r s hrs e u hp,splice_entered G r s hrs e u hg]
  · rw [splice_entered_flip P r s hrs e u hp hcP,splice_entered_flip G r s hrs e u hg hcG]
  · rw [splice_outgoing P r s hrs e u hp,splice_outgoing G r s hrs e u hg]
  · rw [splice_outgoing_flip P r s hrs e u hp hcP,splice_outgoing_flip G r s hrs e u hg hcG]

 theorem cycle_record_ext (n : ℕ) (P G : Pairing R) (r : R)
    (hP : (quotientPhysicalSupport (rowSetoid P) (Quotient.mk _ r)).card=n+1)
    (hG : (quotientPhysicalSupport (rowSetoid G) (Quotient.mk _ r)).card=n+1)
    (hcP : ∀z,P.val (flip z)=flip (P.val z)) (hcG : ∀z,G.val (flip z)=flip (G.val z))
    (hnP : ∀z,P.val z≠flip z) (hnG : ∀z,G.val z≠flip z)
    (hcode : targets n P r=targets n G r) (hbit : lastBit n P r=lastBit n G r)
    (z : Slot R) (hz : (rowSetoid P).r (row z) r) : P.val z=G.val z:=by
  induction n generalizing P G z with
  | zero=>
    have hrow : row z=r:=(quotientPhysicalSupport_card_one_iff (rowSetoid P) r).mp hP _ hz
    exact singleton_class_bit_ext P G r hP hG hcP hcG hnP hnG hbit z hrow
  | succ n ih=>
    let y:=P.val ((r,0),0)
    have hfirst : P.val ((r,0),0)=G.val ((r,0),0):=by
      exact (List.cons.inj hcode).1
    have hrs : r≠y.1.1:=by
      intro h
      have hh:=internal_seed_class_card_one P r hcP hnP h.symm
      omega
    let s:=y.1.1
    let e:=y.1.2
    let u:=y.2
    have hp : P.val ((r,0),0)=((s,e),u):=rfl
    have hg : G.val ((r,0),0)=((s,e),u):=hfirst.symm.trans hp
    let Q:=conjugate P (r,0) (s,e.rev)
    let H:=conjugate G (r,0) (s,e.rev)
    have hQ : (quotientPhysicalSupport (rowSetoid Q) (Quotient.mk _ r)).card=n+1:=by
      have hh:=splice_class_card P r s hrs e u hp hcP
      change (quotientPhysicalSupport (rowSetoid P) (Quotient.mk _ r)).card=
        (quotientPhysicalSupport (rowSetoid Q) (Quotient.mk _ r)).card+1 at hh
      omega
    have hH : (quotientPhysicalSupport (rowSetoid H) (Quotient.mk _ r)).card=n+1:=by
      have hh:=splice_class_card G r s hrs e u hg hcG
      change (quotientPhysicalSupport (rowSetoid G) (Quotient.mk _ r)).card=
        (quotientPhysicalSupport (rowSetoid H) (Quotient.mk _ r)).card+1 at hh
      omega
    have htail : targets n Q r=targets n H r:=by
      simpa only [Q,H,s,e,y,←hfirst] using (List.cons.inj hcode).2
    have hbits : lastBit n Q r=lastBit n H r:=by
      simpa only [lastBit,remainder,Q,H,s,e,y,←hfirst] using hbit
    let S:=angleSwap (r,0) (s,e.rev)
    have hQH : Q.val (S z)=H.val (S z):=by
      have hsr : Quotient.mk (rowSetoid P) s=Quotient.mk _ r:=by
        have hh : (rowSetoid P).r (row (P.val ((r,0),0))) (row ((r,0),0)):=
          Relation.EqvGen.rel _ _ (FiniteIncidence.EdgeStep.edge _)
        exact Quotient.sound (by simpa only [hp,row] using hh)
      have hS : Quotient.mk (rowSetoid P) (row (S z))=Quotient.mk _ (row z):=by
        have hh : (fun a : R×Fin 2=>Quotient.mk (rowSetoid P) a.1) (r,0)=
            (fun a : R×Fin 2=>Quotient.mk (rowSetoid P) a.1) (s,e.rev):=hsr.symm
        exact Equiv.apply_swap_eq_self (v:=fun a : R×Fin 2=>Quotient.mk (rowSetoid P) a.1) hh z.1
      have hsz : (rowSetoid P).r (row (S z)) r:=
        Quotient.exact (hS.trans (Quotient.sound hz))
      rcases (splice_class_iff P r s hrs e u hp hcP _).mp hsz with hs|hs
      · exact splice_deleted_row_maps_equal P G r s hrs e u hp hg hcP hcG (S z) hs
      · exact ih Q H hQ hH (conjugate_commutes P _ _ hcP) (conjugate_commutes G _ _ hcG)
          (conjugate_no_common P _ _ hnP) (conjugate_no_common G _ _ hnG) htail hbits (S z) hs
    have hpr : P.val z=S (Q.val (S z)):=
      (congrArg (fun A : Pairing R=>A.val z) (conjugate_twice P (r,0) (s,e.rev))).symm
    have hgr : G.val z=S (H.val (S z)):=
      (congrArg (fun A : Pairing R=>A.val z) (conjugate_twice G (r,0) (s,e.rev))).symm
    exact hpr.trans ((congrArg S hQH).trans hgr.symm)

/-- The supplied entering mate is omitted from the recorded address list. -/
 theorem entered_cycle_record_ext (n : ℕ) (P G : Pairing R) (r : R)
    (hP : (quotientPhysicalSupport (rowSetoid P) (Quotient.mk _ r)).card=n+2)
    (hG : (quotientPhysicalSupport (rowSetoid G) (Quotient.mk _ r)).card=n+2)
    (hcP : ∀z,P.val (flip z)=flip (P.val z)) (hcG : ∀z,G.val (flip z)=flip (G.val z))
    (hnP : ∀z,P.val z≠flip z) (hnG : ∀z,G.val z≠flip z)
    (hentry : P.val ((r,0),0)=G.val ((r,0),0))
    (hcode : (targets (n+1) P r).tail=(targets (n+1) G r).tail)
    (hbit : lastBit (n+1) P r=lastBit (n+1) G r)
    (z : Slot R) (hz : (rowSetoid P).r (row z) r) : P.val z=G.val z:=by
  apply cycle_record_ext (n+1) P G r hP hG hcP hcG hnP hnG ?_ hbit z hz
  change P.val ((r,0),0)::(targets (n+1) P r).tail=
    G.val ((r,0),0)::(targets (n+1) G r).tail
  rw [hentry,hcode]

 omit [Fintype R] in
 theorem entered_cycle_address_length (n : ℕ) (P : Pairing R) (r : R) :
    ((targets (n+1) P r).tail).length=n:=by
  simp only [List.length_tail,targets_length]
  omega

end QuarticCycle
end EllipsoidFitting.Graph.MatchingEdges

end
