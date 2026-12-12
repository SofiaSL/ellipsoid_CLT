import graph.vertical.root.pair.global
import graph.finite.collision.inherited_joint_fresh_mass
import graph.finite.collision.retained_hit_mask
import graph.vertical.root.pair.source.marker
import graph.vertical.root.pair.intrinsic.global_extension_maps
import graph.finite.clean_endpoint_recovery

/-!
# Unit compact proper

This module collects the following parts, each in its own section:

- `source_pair_lists`: Complete actual retained source-pair lists are normalized by INDEX bijections. Source copies and ordered distinct marker occurrences remain separate, even when class endpoints repeat. The resulting li
- `unit_compact_proper`: Properness under the actual retained-unit re-splitting of any given coherent global clean witness. All terminal circle classes, including isolated ghosts and the true outer trace quotient, remain in t
-/

/-! ## `source_pair_lists` -/

section

/-! Complete actual retained source-pair lists are normalized by INDEX
bijections. Source copies and ordered distinct marker occurrences remain
separate, even when class endpoints repeat. The resulting lists depend
only on the true terminal and increasing per-strand hit counts. This is
list permutation after a genuine class rename, not Code permutation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource MultiWalkSource.RawCleanUnitState FiniteCollision
variable {B : Type} [Fintype B] {N : ℕ}

private theorem markerIndexedEnumeration_perm {A C V : Type} [Fintype A] [Fintype C]
    (E : A≃C) (f : A→ V) (g : C→ V) (h : ∀a,g (E a)=f a) :
    (List.ofFn (fun i=>f ((Fintype.equivFin A).symm i))).Perm
      (List.ofFn (fun i=>g ((Fintype.equivFin C).symm i))) := by
  let xs:=List.ofFn (Fintype.equivFin A).symm
  let ys:=List.ofFn (Fintype.equivFin C).symm
  have hx : xs.Nodup:=List.nodup_ofFn.mpr (Fintype.equivFin A).symm.injective
  have hy : ys.Nodup:=List.nodup_ofFn.mpr (Fintype.equivFin C).symm.injective
  have hxmem (a : A) : a∈xs:=List.mem_ofFn.mpr ⟨(Fintype.equivFin A) a,(Fintype.equivFin A).symm_apply_apply a⟩
  have hymem (c : C) : c∈ys:=List.mem_ofFn.mpr ⟨(Fintype.equivFin C) c,(Fintype.equivFin C).symm_apply_apply c⟩
  have hp : (xs.map E).Perm ys:=by
    apply (List.perm_ext_iff_of_nodup (hx.map E.injective) hy).mpr
    intro c
    exact ⟨fun _=>hymem c,fun _=>List.mem_map.mpr ⟨E.symm c,hxmem _,E.apply_symm_apply c⟩⟩
  simpa only [xs,ys,List.map_ofFn,Function.comp_def,h] using hp.map g

private theorem markerFilteredEnumeration_perm {A C V : Type} [Fintype A] [Fintype C]
    (p : A→ Prop) (f : A→ Option V) (E : {a //p a}≃C) (g : C→ V)
    (hs : ∀a : {a //p a},f a.val=some (g (E a)))
    (hn : ∀a,¬p a→ f a=none) :
    ((List.ofFn (Fintype.equivFin A).symm).filterMap f).Perm
      (List.ofFn (fun i=>g ((Fintype.equivFin C).symm i))) := by
  let xs:=List.ofFn (Fintype.equivFin A).symm
  let ys:=List.ofFn (Fintype.equivFin {a //p a}).symm
  have hx : xs.Nodup:=List.nodup_ofFn.mpr (Fintype.equivFin A).symm.injective
  have hy : ys.Nodup:=List.nodup_ofFn.mpr (Fintype.equivFin {a //p a}).symm.injective
  have hxmem (a : A) : a∈xs:=List.mem_ofFn.mpr ⟨(Fintype.equivFin A) a,(Fintype.equivFin A).symm_apply_apply a⟩
  have hymem (c : {a //p a}) : c∈ys:=List.mem_ofFn.mpr ⟨(Fintype.equivFin _) c,(Fintype.equivFin _).symm_apply_apply c⟩
  have hp : (xs.filter (fun a=>decide (p a))).Perm (ys.map Subtype.val):=by
    apply (List.perm_ext_iff_of_nodup (hx.filter _) (hy.map Subtype.val_injective)).mpr
    intro a
    constructor
    · intro ha
      have hpa : p a:=by simpa using (List.mem_filter.mp ha).2
      exact List.mem_map.mpr ⟨⟨a,hpa⟩,hymem _,rfl⟩
    · intro ha
      obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ha
      exact List.mem_filter.mpr ⟨hxmem _,by simpa using z.property⟩
  have hdrop : (xs.filter (fun a=>decide (p a))).filterMap f=xs.filterMap f:=by
    induction xs with
    | nil =>rfl
    | cons a l ih =>
      by_cases ha : p a
      · simp [ha,List.filterMap_cons,ih]
      · simp [ha,hn a ha,ih]
  have hmap : (ys.map Subtype.val).filterMap f=ys.map (fun a=>g (E a)):=by
    rw [List.filterMap_map]
    exact List.filterMap_eq_map_iff_forall_eq_some.mpr (fun a _=>hs a)
  have he := markerIndexedEnumeration_perm E (fun a=>g (E a)) g (fun _=>rfl)
  have he' : (ys.map (fun a=>g (E a))).Perm
      (List.ofFn (fun i=>g ((Fintype.equivFin C).symm i))):=by
    simpa only [ys,List.map_ofFn,Function.comp_def] using he
  change (xs.filterMap f).Perm _
  rw [←hdrop]
  have ht : ((ys.map Subtype.val).filterMap f).Perm
      (List.ofFn (fun i=>g ((Fintype.equivFin C).symm i))):=hmap.symm ▸ he'
  exact (hp.filterMap f).trans ht

private noncomputable def markerRetainedPairEquiv {A C : Type} (p : A→ Prop)
    (E : {a //p a}≃C) :
    {z : {z : A×A //z.1≠z.2} //p z.val.1∧p z.val.2} ≃
      {z : C×C //z.1≠z.2} where
  toFun z:=⟨(E ⟨z.val.val.1,z.property.1⟩,E ⟨z.val.val.2,z.property.2⟩),
    fun he=>z.val.property (congrArg Subtype.val (E.injective he))⟩
  invFun z:=⟨⟨((E.symm z.val.1).val,(E.symm z.val.2).val),fun he=>z.property
    (E.symm.injective (Subtype.ext he))⟩,⟨(E.symm z.val.1).property,(E.symm z.val.2).property⟩⟩
  left_inv z:=by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val (E.symm_apply_apply _))
      (congrArg Subtype.val (E.symm_apply_apply _))
  right_inv z:=Subtype.ext (Prod.ext (E.apply_symm_apply _) (E.apply_symm_apply _))

private noncomputable def markerRetainedSigmaPairEquiv {A C : B→ Type}
    (p : ∀a,A a→ Prop) (E : ∀a,{m //p a m}≃C a) :
    {z : (Σa : B,{z : A a×A a //z.1≠z.2}) //p z.1 z.2.val.1∧p z.1 z.2.val.2} ≃
      Σa : B,{z : C a×C a //z.1≠z.2} :=
  (show {z : (Σa : B,{z : A a×A a //z.1≠z.2}) //p z.1 z.2.val.1∧p z.1 z.2.val.2} ≃
      Σa : B,{z : {z : A a×A a //z.1≠z.2} //p a z.val.1∧p a z.val.2} from
    {toFun:=fun z=>⟨z.val.1,⟨z.val.2,z.property⟩⟩
     invFun:=fun z=>⟨⟨z.1,z.2.val⟩,z.2.property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}).trans
    (Equiv.sigmaCongrRight (fun a=>markerRetainedPairEquiv (p a) (E a)))

private noncomputable def retainedMarkerPoint {A L J C : Type} {s : Setoid A}
    (E : Quotient s≃Quotient (⊥ : Setoid L)⊕J) (rename : L→ C) (q : Quotient s) : Option C :=
  match E q with | .inl t=>some (rename (Quotient.out t)) | .inr _=>none

private theorem markerBot_out_mk {A : Type} (a : A) :
    Quotient.out (Quotient.mk (⊥ : Setoid A) a)=a := by
  change (⊥ : Setoid A).r (Quotient.out (Quotient.mk (⊥ : Setoid A) a)) a
  exact Quotient.exact (Quotient.out_eq (Quotient.mk (⊥ : Setoid A) a))

private theorem retainedMarkerPoint_unit {A T U C : Type} {s : Setoid A} [DecidableEq U]
    (E : Quotient s≃T⊕U) (H : Finset U) (rename : T⊕{u //u∈H}→ C)
    (q : Quotient s) (x : T⊕U) (hx : E q=x) :
    retainedMarkerPoint (retainedUnitQuotientChart E H) rename q=
      Sum.elim (fun t=>some (rename (.inl t)))
        (fun u=>if h : u∈H then some (rename (.inr ⟨u,h⟩)) else none) x := by
  unfold retainedMarkerPoint retainedUnitQuotientChart
  rw [Equiv.trans_apply,Equiv.trans_apply,hx]
  cases x with
  | inl t =>
    exact congrArg (fun a=>some (rename a))
      (markerBot_out_mk (Sum.inl t : T⊕{u : U //u∈H}))
  | inr u =>
    by_cases hu : u∈H
    · simp only [retainedUnitSplit,Equiv.coe_fn_mk,Sum.elim,dite_eq_left hu]
      exact congrArg (fun a=>some (rename a))
        (markerBot_out_mk (Sum.inr ⟨u,hu⟩ : T⊕{u : U //u∈H}))
    · simp only [retainedUnitSplit,Equiv.coe_fn_mk,Sum.elim,dite_eq_right hu]
      rfl

private theorem retainedMarkerPoint_coordinate {A T U V C : Type} {s : Setoid A} [DecidableEq U]
    (E : Quotient s≃T⊕(U×V)) (H : Finset U) (rename : T⊕({u //u∈H}×V)→ C)
    (q : Quotient s) (x : T⊕(U×V)) (hx : E q=x) :
    retainedMarkerPoint (retainedCoordinateQuotientChart V E H) rename q=
      Sum.elim (fun t=>some (rename (.inl t)))
        (fun z=>if h : z.1∈H then some (rename (.inr (⟨z.1,h⟩,z.2))) else none) x := by
  unfold retainedMarkerPoint retainedCoordinateQuotientChart
  rw [Equiv.trans_apply,Equiv.trans_apply,hx]
  cases x with
  | inl t =>
    exact congrArg (fun a=>some (rename a))
      (markerBot_out_mk (Sum.inl t : T⊕({u : U //u∈H}×V)))
  | inr z =>
    by_cases hu : z.1∈H
    · simp only [retainedCoordinateSplit,Equiv.coe_fn_mk,Sum.elim,dite_eq_left hu]
      exact congrArg (fun a=>some (rename a))
        (markerBot_out_mk (Sum.inr (⟨z.1,hu⟩,z.2) : T⊕({u : U //u∈H}×V)))
    · simp only [retainedCoordinateSplit,Equiv.coe_fn_mk,Sum.elim,dite_eq_right hu]
      rfl

private theorem retainedMarkerPoint_pair {A L J C : Type} {s : Setoid A}
    (E : Quotient s≃Quotient (⊥ : Setoid L)⊕J) (rename : L→ C) (x y : A) :
    (retainedPairPullback E (x,y)).map (fun p=>(rename p.1,rename p.2))=
      match retainedMarkerPoint E rename (Quotient.mk s x),retainedMarkerPoint E rename (Quotient.mk s y) with
      | some a,some b=>some (a,b) | _,_=>none := by
  unfold retainedPairPullback retainedMarkerPoint
  cases E (Quotient.mk s x) <;> cases E (Quotient.mk s y) <;> rfl

abbrev NormalizedHitRowPairIndex (σ : B→ FramedShape) (κ : B→ Fin 3)
    (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) (h : Fin N→ℕ) :=
  Σa : B,{p : NormalizedHitRowMarker σ κ T h a×NormalizedHitRowMarker σ κ T h a //p.1≠p.2}
abbrev NormalizedHitCirclePairIndex (σ : B→ FramedShape) (κ : B→ Fin 3)
    (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) (h : Fin N→ℕ) :=
  Σa : B,{p : NormalizedHitCircleMarker σ κ T h a×NormalizedHitCircleMarker σ κ T h a //p.1≠p.2}

noncomputable def normalizedHitRowMarkerClass (σ : B→ FramedShape) (κ : B→ Fin 3)
    (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) (h : Fin N→ℕ) (a : B) :
    NormalizedHitRowMarker σ κ T h a→ WriterRowClass σ κ T⊕(Σi : Fin N,Fin (h i))
  | .inl m=>.inl (Quotient.mk _ (sourceRowMarkerAt σ T.length a m))
  | .inr z=>.inr z.val
noncomputable def normalizedHitCircleMarkerClass (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) (h : Fin N→ℕ) (a : B) :
    NormalizedHitCircleMarker σ κ T h a→ WriterCircleClass σ κ next T⊕((Σi : Fin N,Fin (h i))×Fin 2)
  | .inl m=>.inl (Quotient.mk _ (sourceCircleMarkerAt σ T.length a m))
  | .inr z=>.inr z.val
noncomputable def normalizedHitRowPairs (σ : B→ FramedShape) (κ : B→ Fin 3)
    (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) (h : Fin N→ℕ) :=
  indexedEdges (fun z : NormalizedHitRowPairIndex σ κ T h=>
    (normalizedHitRowMarkerClass σ κ T h z.1 z.2.val.1,normalizedHitRowMarkerClass σ κ T h z.1 z.2.val.2))
noncomputable def normalizedHitCirclePairs (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    (T : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N) (h : Fin N→ℕ) :=
  indexedEdges (fun z : NormalizedHitCirclePairIndex σ κ T h=>
    (normalizedHitCircleMarkerClass σ κ next T h z.1 z.2.val.1,normalizedHitCircleMarkerClass σ κ next T h z.1 z.2.val.2))

section Actual
variable (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
  (X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (hX : StructurallyAdmissibleAt σ κ X.length next X.raw) (H : Finset (IntrinsicUnit X))

noncomputable def retainedRowHitIndexEquiv :
    WriterRowClass σ κ (cleanStreamEquiv X).1.val⊕{u : IntrinsicUnit X //u∈H} ≃
      WriterRowClass σ κ (cleanStreamEquiv X).1.val⊕HitUnitIndex X H :=
  Equiv.sumCongr (Equiv.refl _) (hitUnitIndexEquiv X H).symm
noncomputable def retainedCircleHitIndexEquiv :
    WriterCircleClass σ κ next (cleanStreamEquiv X).1.val⊕({u : IntrinsicUnit X //u∈H}×Fin 2) ≃
      WriterCircleClass σ κ next (cleanStreamEquiv X).1.val⊕(HitUnitIndex X H×Fin 2) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (hitUnitIndexEquiv X H).symm (Equiv.refl _))

private theorem retainedRowPoint_some (a : B)
    (z : NormalizedHitRowMarker σ κ (cleanStreamEquiv X).1.val (hitUnitCount X H) a) :
    retainedMarkerPoint (retainedUnitQuotientChart (terminalRowQuotientEquiv σ κ next X) H) (retainedRowHitIndexEquiv σ κ X H)
      (Quotient.mk _ (sourceRowMarkerAt σ X.length a ((retainedSourceRowMarkerEquiv σ κ next X hX H a).symm z).val))=
        some (normalizedHitRowMarkerClass σ κ (cleanStreamEquiv X).1.val (hitUnitCount X H) a z) := by
  cases z with
  | inl m =>
    have h:=retainedMarkerPoint_unit (terminalRowQuotientEquiv σ κ next X) H (retainedRowHitIndexEquiv σ κ X H) _ _
      (retainedSourceRowMarkerEquiv_class_old σ κ next X hX H a m)
    simpa only [Sum.elim,Sum.map,Prod.map,Function.comp_apply,normalizedHitRowMarkerClass,retainedRowHitIndexEquiv,Equiv.sumCongr_apply,Equiv.refl_apply] using h
  | inr z =>
    have h:=retainedMarkerPoint_unit (terminalRowQuotientEquiv σ κ next X) H (retainedRowHitIndexEquiv σ κ X H) _ _
      (retainedSourceRowMarkerEquiv_class_fresh σ κ next X hX H a z)
    simpa only [Sum.elim,Sum.map,Prod.map,Function.comp_apply,dite_eq_left (hitUnitIndexEquiv X H z.val).property,retainedRowHitIndexEquiv,
      Equiv.sumCongr_apply,Equiv.refl_apply,Subtype.coe_eta,Equiv.symm_apply_apply,normalizedHitRowMarkerClass] using h

private theorem retainedRowPoint_none (a : B)
    (m : SourceRowMarker (σ a) (X.length (.inr a)))
    (hm : ¬sourceRowMarkerRetained σ κ next X hX H a m) :
    retainedMarkerPoint (retainedUnitQuotientChart (terminalRowQuotientEquiv σ κ next X) H) (retainedRowHitIndexEquiv σ κ X H)
      (Quotient.mk _ (sourceRowMarkerAt σ X.length a m))=none := by
  obtain ⟨z,rfl⟩:=(normalizedSourceRowMarkerEquiv σ κ next X hX a).symm.surjective m
  cases z with
  | inl m =>
    simp only [Sum.elim,sourceRowMarkerRetained,Equiv.apply_symm_apply] at hm
    exact (hm True.intro).elim
  | inr z =>
    have hz : z.val∉H:=by
      simpa only [Sum.elim,sourceRowMarkerRetained,Equiv.apply_symm_apply] using hm
    have h:=retainedMarkerPoint_unit (terminalRowQuotientEquiv σ κ next X) H (retainedRowHitIndexEquiv σ κ X H) _ _
      (normalizedSourceRowMarkerEquiv_class_fresh σ κ next X hX a z)
    simpa only [Sum.elim,dite_eq_right hz] using h

private theorem retainedCirclePoint_some (a : B)
    (z : NormalizedHitCircleMarker σ κ (cleanStreamEquiv X).1.val (hitUnitCount X H) a) :
    retainedMarkerPoint (retainedCoordinateQuotientChart (Fin 2) (terminalCircleQuotientEquiv σ κ next X) H) (retainedCircleHitIndexEquiv σ κ next X H)
      (Quotient.mk _ (sourceCircleMarkerAt σ X.length a ((retainedSourceCircleMarkerEquiv σ κ next X hX H a).symm z).val))=
        some (normalizedHitCircleMarkerClass σ κ next (cleanStreamEquiv X).1.val (hitUnitCount X H) a z) := by
  cases z with
  | inl m =>
    have h:=retainedMarkerPoint_coordinate (terminalCircleQuotientEquiv σ κ next X) H (retainedCircleHitIndexEquiv σ κ next X H) _ _
      (retainedSourceCircleMarkerEquiv_class_old σ κ next X hX H a m)
    simpa only [Sum.elim,Sum.map,Prod.map,Function.comp_apply,normalizedHitCircleMarkerClass,retainedCircleHitIndexEquiv,Equiv.sumCongr_apply,Equiv.refl_apply] using h
  | inr z =>
    have h:=retainedMarkerPoint_coordinate (terminalCircleQuotientEquiv σ κ next X) H (retainedCircleHitIndexEquiv σ κ next X H) _ _
      (retainedSourceCircleMarkerEquiv_class_fresh σ κ next X hX H a z)
    simpa only [Sum.elim,Sum.map,Prod.map,Function.comp_apply,dite_eq_left (hitUnitIndexEquiv X H z.val.1).property,retainedCircleHitIndexEquiv,
      Equiv.sumCongr_apply,Equiv.prodCongr_apply,Equiv.refl_apply,Subtype.coe_eta,Equiv.symm_apply_apply,
      normalizedHitCircleMarkerClass] using h

private theorem retainedCirclePoint_none (a : B)
    (m : SourceCircleMarker (σ a) (X.length (.inr a)))
    (hm : ¬sourceCircleMarkerRetained σ κ next X hX H a m) :
    retainedMarkerPoint (retainedCoordinateQuotientChart (Fin 2) (terminalCircleQuotientEquiv σ κ next X) H) (retainedCircleHitIndexEquiv σ κ next X H)
      (Quotient.mk _ (sourceCircleMarkerAt σ X.length a m))=none := by
  obtain ⟨z,rfl⟩:=(normalizedSourceCircleMarkerEquiv σ κ next X hX a).symm.surjective m
  cases z with
  | inl m =>
    simp only [Sum.elim,sourceCircleMarkerRetained,Equiv.apply_symm_apply] at hm
    exact (hm True.intro).elim
  | inr z =>
    have hz : z.val.1∉H:=by
      simpa only [Sum.elim,sourceCircleMarkerRetained,Equiv.apply_symm_apply] using hm
    have h:=retainedMarkerPoint_coordinate (terminalCircleQuotientEquiv σ κ next X) H (retainedCircleHitIndexEquiv σ κ next X H) _ _
      (normalizedSourceCircleMarkerEquiv_class_fresh σ κ next X hX a z)
    simpa only [Sum.elim,dite_eq_right hz] using h

include hX in
/-- Every retained original ordered marker-pair occurrence survives;
only its genuine old/hit class address is renamed. -/
theorem retainedSourceRowPairs_perm :
    ((retainedLowerPairs (retainedUnitQuotientChart (terminalRowQuotientEquiv σ κ next X) H) (sourceRowForbiddenAt σ X.length)).map
      (fun p=>((retainedRowHitIndexEquiv σ κ X H) p.1,(retainedRowHitIndexEquiv σ κ X H) p.2))).Perm
        (normalizedHitRowPairs σ κ (cleanStreamEquiv X).1.val (hitUnitCount X H)) := by
  let p : SourceRowPairIndexAt σ X.length→ Prop:=fun z=>
    sourceRowMarkerRetained σ κ next X hX H z.1 z.2.val.1∧
      sourceRowMarkerRetained σ κ next X hX H z.1 z.2.val.2
  let E := markerRetainedSigmaPairEquiv
    (fun a=>sourceRowMarkerRetained σ κ next X hX H a)
    (fun a=>retainedSourceRowMarkerEquiv σ κ next X hX H a)
  let f : SourceRowPairIndexAt σ X.length→ Option _:=fun z=>
    (retainedPairPullback (retainedUnitQuotientChart (terminalRowQuotientEquiv σ κ next X) H) (sourceRowPairEndsAt σ X.length z)).map
      (fun p=>((retainedRowHitIndexEquiv σ κ X H) p.1,(retainedRowHitIndexEquiv σ κ X H) p.2))
  let g : NormalizedHitRowPairIndex σ κ (cleanStreamEquiv X).1.val (hitUnitCount X H)→_:=fun z=>
    (normalizedHitRowMarkerClass σ κ (cleanStreamEquiv X).1.val (hitUnitCount X H) z.1 z.2.val.1,normalizedHitRowMarkerClass σ κ (cleanStreamEquiv X).1.val (hitUnitCount X H) z.1 z.2.val.2)
  have hs (z : {z //p z}) : f z.val=some (g (E z)):=by
    have h1:=retainedRowPoint_some σ κ next X hX H z.val.1
      (retainedSourceRowMarkerEquiv σ κ next X hX H z.val.1 ⟨z.val.2.val.1,z.property.1⟩)
    have h2:=retainedRowPoint_some σ κ next X hX H z.val.1
      (retainedSourceRowMarkerEquiv σ κ next X hX H z.val.1 ⟨z.val.2.val.2,z.property.2⟩)
    simp only [Equiv.symm_apply_apply] at h1 h2
    unfold f
    rw [sourceRowPairEndsAt,retainedMarkerPoint_pair,h1,h2]
    rfl
  have hn (z : SourceRowPairIndexAt σ X.length) (hz : ¬p z) : f z=none:=by
    rcases not_and_or.mp hz with h1|h2
    · have h:=retainedRowPoint_none σ κ next X hX H z.1 z.2.val.1 h1
      unfold f
      rw [sourceRowPairEndsAt,retainedMarkerPoint_pair,h]
    · have h:=retainedRowPoint_none σ κ next X hX H z.1 z.2.val.2 h2
      unfold f
      rw [sourceRowPairEndsAt,retainedMarkerPoint_pair,h]
      cases retainedMarkerPoint (retainedUnitQuotientChart (terminalRowQuotientEquiv σ κ next X) H) (retainedRowHitIndexEquiv σ κ X H)
        (Quotient.mk _ (sourceRowMarkerAt σ X.length z.1 z.2.val.1)) <;> rfl
  have hp:=markerFilteredEnumeration_perm p f E g hs hn
  have hl : (retainedLowerPairs (retainedUnitQuotientChart (terminalRowQuotientEquiv σ κ next X) H) (sourceRowForbiddenAt σ X.length)).map
      (fun p=>((retainedRowHitIndexEquiv σ κ X H) p.1,(retainedRowHitIndexEquiv σ κ X H) p.2))=
      (List.ofFn (Fintype.equivFin (SourceRowPairIndexAt σ X.length)).symm).filterMap f := by
    have he : sourceRowForbiddenAt σ X.length=
        (List.ofFn (Fintype.equivFin (SourceRowPairIndexAt σ X.length)).symm).map
          (sourceRowPairEndsAt σ X.length) := by
      simp only [sourceRowForbiddenAt,indexedEdges,List.map_ofFn,Function.comp_def]
    unfold retainedLowerPairs
    rw [he,List.filterMap_map,List.map_filterMap]
    rfl
  rw [hl]
  exact hp

include hX in
/-- Every retained original ordered marker-pair occurrence survives;
only its genuine old/hit class address is renamed. -/
theorem retainedSourceCirclePairs_perm :
    ((retainedLowerPairs (retainedCoordinateQuotientChart (Fin 2) (terminalCircleQuotientEquiv σ κ next X) H) (sourceCircleForbiddenAt σ X.length)).map
      (fun p=>((retainedCircleHitIndexEquiv σ κ next X H) p.1,(retainedCircleHitIndexEquiv σ κ next X H) p.2))).Perm
        (normalizedHitCirclePairs σ κ next (cleanStreamEquiv X).1.val (hitUnitCount X H)) := by
  let p : SourceCirclePairIndexAt σ X.length→ Prop:=fun z=>
    sourceCircleMarkerRetained σ κ next X hX H z.1 z.2.val.1∧
      sourceCircleMarkerRetained σ κ next X hX H z.1 z.2.val.2
  let E := markerRetainedSigmaPairEquiv
    (fun a=>sourceCircleMarkerRetained σ κ next X hX H a)
    (fun a=>retainedSourceCircleMarkerEquiv σ κ next X hX H a)
  let f : SourceCirclePairIndexAt σ X.length→ Option _:=fun z=>
    (retainedPairPullback (retainedCoordinateQuotientChart (Fin 2) (terminalCircleQuotientEquiv σ κ next X) H) (sourceCirclePairEndsAt σ X.length z)).map
      (fun p=>((retainedCircleHitIndexEquiv σ κ next X H) p.1,(retainedCircleHitIndexEquiv σ κ next X H) p.2))
  let g : NormalizedHitCirclePairIndex σ κ (cleanStreamEquiv X).1.val (hitUnitCount X H)→_:=fun z=>
    (normalizedHitCircleMarkerClass σ κ next (cleanStreamEquiv X).1.val (hitUnitCount X H) z.1 z.2.val.1,normalizedHitCircleMarkerClass σ κ next (cleanStreamEquiv X).1.val (hitUnitCount X H) z.1 z.2.val.2)
  have hs (z : {z //p z}) : f z.val=some (g (E z)):=by
    have h1:=retainedCirclePoint_some σ κ next X hX H z.val.1
      (retainedSourceCircleMarkerEquiv σ κ next X hX H z.val.1 ⟨z.val.2.val.1,z.property.1⟩)
    have h2:=retainedCirclePoint_some σ κ next X hX H z.val.1
      (retainedSourceCircleMarkerEquiv σ κ next X hX H z.val.1 ⟨z.val.2.val.2,z.property.2⟩)
    simp only [Equiv.symm_apply_apply] at h1 h2
    unfold f
    rw [sourceCirclePairEndsAt,retainedMarkerPoint_pair,h1,h2]
    rfl
  have hn (z : SourceCirclePairIndexAt σ X.length) (hz : ¬p z) : f z=none:=by
    rcases not_and_or.mp hz with h1|h2
    · have h:=retainedCirclePoint_none σ κ next X hX H z.1 z.2.val.1 h1
      unfold f
      rw [sourceCirclePairEndsAt,retainedMarkerPoint_pair,h]
    · have h:=retainedCirclePoint_none σ κ next X hX H z.1 z.2.val.2 h2
      unfold f
      rw [sourceCirclePairEndsAt,retainedMarkerPoint_pair,h]
      cases retainedMarkerPoint (retainedCoordinateQuotientChart (Fin 2) (terminalCircleQuotientEquiv σ κ next X) H) (retainedCircleHitIndexEquiv σ κ next X H)
        (Quotient.mk _ (sourceCircleMarkerAt σ X.length z.1 z.2.val.1)) <;> rfl
  have hp:=markerFilteredEnumeration_perm p f E g hs hn
  have hl : (retainedLowerPairs (retainedCoordinateQuotientChart (Fin 2) (terminalCircleQuotientEquiv σ κ next X) H) (sourceCircleForbiddenAt σ X.length)).map
      (fun p=>((retainedCircleHitIndexEquiv σ κ next X H) p.1,(retainedCircleHitIndexEquiv σ κ next X H) p.2))=
      (List.ofFn (Fintype.equivFin (SourceCirclePairIndexAt σ X.length)).symm).filterMap f := by
    have he : sourceCircleForbiddenAt σ X.length=
        (List.ofFn (Fintype.equivFin (SourceCirclePairIndexAt σ X.length)).symm).map
          (sourceCirclePairEndsAt σ X.length) := by
      simp only [sourceCircleForbiddenAt,indexedEdges,List.map_ofFn,Function.comp_def]
    unfold retainedLowerPairs
    rw [he,List.filterMap_map,List.map_filterMap]
    rfl
  rw [hl]
  exact hp

end Actual
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end

/-! ## `unit_compact_proper` -/

section

/-! Properness under the actual retained-unit re-splitting of any given
coherent global clean witness. All terminal circle classes, including
isolated ghosts and the true outer trace quotient, remain in the retained
bottom quotient. No global witness is constructed here. -/
open scoped Classical
namespace EllipsoidFitting.Graph.FiniteCollision
variable {A U T : Type} [DecidableEq U] {s : Setoid A}

theorem retainedCoordinateQuotientChart_symm_terminal
    (E : Quotient s≃T⊕(U×Fin 2)) (H : Finset U) (q : T) :
    (retainedCoordinateQuotientChart (Fin 2) E H).symm
      (.inl (Quotient.mk (⊥ : Setoid (T⊕({u : U //u∈H}×Fin 2))) (.inl q)))=
      E.symm (.inl q) := by
  apply (retainedCoordinateQuotientChart (Fin 2) E H).injective
  rw [Equiv.apply_symm_apply]
  simp [retainedCoordinateQuotientChart,retainedCoordinateSplit,Setoid.quotientBotEquiv]
end EllipsoidFitting.Graph.FiniteCollision

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk
open InitialWrapHermite MultiWalkSource FiniteCollision
open MultiWalkSource.RawCleanUnitState
variable {B : Type} [Fintype B] {N d : ℕ}

abbrev RetainedUnitCircleClass (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    (t X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (H : Finset (IntrinsicUnit X)) :=
  Quotient (⊥ : Setoid (WriterCircleClass σ κ next t⊕
    ({z : IntrinsicUnit X //z∈H}×Fin 2)))

def retainedProper (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
    (t X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
    (H : Finset (IntrinsicUnit X)) (g : RetainedUnitCircleClass σ κ next t X H→ Fin d) : Prop :=
  CompactPortProperAt σ κ t.length next t.raw
      (fun q=>g (Quotient.mk _ (.inl q)))∧
    ∀z : {z : IntrinsicUnit X //z∈H},
      Function.Injective (fun u : Fin 2=>g (Quotient.mk _ (.inr (z,u))))

variable (σ : B→ FramedShape) (κ : B→ Fin 3) (next : B→ B)
  (t X : RawCleanUnitState (retainedDegree σ κ) (retainedAttachment σ) N)
  (W : GlobalCleanWitness σ κ next t X) (H : Finset (IntrinsicUnit X))

noncomputable def retainedUnitOldCoordinates (g : WriterCircleClass σ κ next X→ Fin d) :
    RetainedUnitCircleClass σ κ next t X H→ Fin d :=
  fun q=>g ((retainedCoordinateQuotientChart (Fin 2) W.circleClass H).symm (.inl q))

noncomputable def retainedUnitFreshCoordinates (g : WriterCircleClass σ κ next X→ Fin d) :
    {z : IntrinsicUnit X //z∉H}×Fin 2→ Fin d :=
  fun q=>g ((retainedCoordinateQuotientChart (Fin 2) W.circleClass H).symm (.inr q))

theorem retainedUnitOldCoordinates_terminal
    (g : WriterCircleClass σ κ next X→ Fin d) (q : WriterCircleClass σ κ next t) :
    retainedUnitOldCoordinates σ κ next t X W H g (Quotient.mk _ (.inl q))=
      g (W.circleClass.symm (.inl q)) := by
  unfold retainedUnitOldCoordinates
  rw [retainedCoordinateQuotientChart_symm_terminal]

theorem retainedUnitOldCoordinates_retained
    (g : WriterCircleClass σ κ next X→ Fin d) (z : {z : IntrinsicUnit X //z∈H}) (u : Fin 2) :
    retainedUnitOldCoordinates σ κ next t X W H g (Quotient.mk _ (.inr (z,u)))=
      g (W.circleClass.symm (.inr (z.val,u))) := by
  unfold retainedUnitOldCoordinates
  rw [retainedCoordinateQuotientChart_symm_retained]

theorem retainedUnitFreshCoordinates_fresh
    (g : WriterCircleClass σ κ next X→ Fin d) (z : {z : IntrinsicUnit X //z∉H}) (u : Fin 2) :
    retainedUnitFreshCoordinates σ κ next t X W H g (z,u)=
      g (W.circleClass.symm (.inr (z.val,u))) := by
  unfold retainedUnitFreshCoordinates
  rw [retainedCoordinateQuotientChart_symm_fresh]

/-- A literal properness split on the actual full-circle chart, with no
source-injection premise and no restriction on the label dimension. -/
theorem compactPortProper_retainedUnit_iff
    (g : WriterCircleClass σ κ next X→ Fin d) :
    CompactPortProperAt σ κ X.length next X.raw g ↔
      retainedProper σ κ next t X H (retainedUnitOldCoordinates σ κ next t X W H g)∧
        FreshUnitProper (retainedUnitFreshCoordinates σ κ next t X W H g) := by
  rw [W.compactProper]
  constructor
  · rintro ⟨ht,hu⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · simpa only [retainedUnitOldCoordinates_terminal] using ht
    · intro z
      simpa only [retainedUnitOldCoordinates_retained] using hu z.val
    · intro z
      simpa only [retainedUnitFreshCoordinates_fresh] using hu z.val
  · rintro ⟨⟨ht,hH⟩,hF⟩
    refine ⟨?_,?_⟩
    · simpa only [retainedUnitOldCoordinates_terminal] using ht
    · intro z
      by_cases hz : z∈H
      · simpa only [retainedUnitOldCoordinates_retained] using hH ⟨z,hz⟩
      · simpa only [retainedUnitFreshCoordinates_fresh] using hF ⟨z,hz⟩
end EllipsoidFitting.Graph.VerticalRootPairGramWick.FixedSourceWalk

end
