import graph.offdiag.schur.source.boundary_angular_pair
import graph.offdiag.schur.root.h2_angular_receiver
import graph.offdiag.schur.source.ordinary_source_budget
import graph.offdiag.schur.mixed.copy_connectivity
import graph.offdiag.schur.normal.row_return_charge
import graph.matching.fiber_uncut_row_label
import graph.three

/-!
# Row join euler

This module collects the following parts, each in its own section:

- `angular_matching`: The actual angular matching in every scalar output sector. Inactive output H₂ slots are deleted from the original all-active chart; the original angular involution preserves this literal subset.
- `angular_no_common`: An actual colored Gaussian mate cannot be an angular mate in any scalar output sector. Equal angular columns force true H₂ factors on both sides; their original common row then forces the same Hermite
- `angular_faces`: Genuine angular face owners in all scalar sectors. Only an inactive output owner's two absent slots are removed; its empty physical circle remains accounted for by the explicit inactive-copy count.
- `row_join_euler`: The actual mixed-sector row-joined Euler ledger. Empty output circles remain in the full coordinate quotient and the exact original Gaussian slot count. Their two corrections cancel in the row-joined 
-/

/-! ## `angular_matching` -/

section

/-! The actual angular matching in every scalar output sector. Inactive
output H₂ slots are deleted from the original all-active chart; the
original angular involution preserves this literal subset. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type} [Fintype I]

 omit [Fintype I] in
 theorem sectorDegree_le_active (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (f : Factor τ l) : sectorDegree τ l s f ≤ sectorDegree τ l (fun _=>0) f:=by
  cases f with
  | inl f=>rfl
  | inr b=>
    change VerticalDiagonalMixedRootWick.rootDegree (s b)≤2
    simp only [VerticalDiagonalMixedRootWick.rootDegree]
    split_ifs <;> omega

def activeSlotKeep (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) : Prop:=
  ∀b,z.1=.inr b→ s b=0

omit [Fintype I] in
private theorem activeSlotKeep_degree (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) (hz : activeSlotKeep τ l s z) :
    sectorDegree τ l s z.1=sectorDegree τ l (fun _=>0) z.1:=by
  rcases z with ⟨f,u⟩
  cases f with
  | inl f=>rfl
  | inr b=>
    have hb:=hz b rfl
    simp only [sectorDegree,Sum.elim_inr,hb]

noncomputable def activeSlotInclusion (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (z : GlobalSlots (sectorDegree τ l s)) : GlobalSlots (sectorDegree τ l (fun _=>0)):=
  ⟨z.1,⟨z.2.val,lt_of_lt_of_le z.2.isLt (sectorDegree_le_active τ l s z.1)⟩⟩

 omit [Fintype I] in
 theorem activeSlotInclusion_keep (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (z : GlobalSlots (sectorDegree τ l s)) : activeSlotKeep τ l s (activeSlotInclusion τ l s z):=by
  intro b hb
  change z.1=.inr b at hb
  have hd : sectorDegree τ l s z.1=VerticalDiagonalMixedRootWick.rootDegree (s b):=
    congrArg (sectorDegree τ l s) hb
  have hu : z.2.val< VerticalDiagonalMixedRootWick.rootDegree (s b):=z.2.isLt.trans_eq hd
  by_contra hs
  simp only [VerticalDiagonalMixedRootWick.rootDegree,ite_eq_right hs] at hu
  omega

noncomputable def activeSlotEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) :
    GlobalSlots (sectorDegree τ l s)≃
      {z : GlobalSlots (sectorDegree τ l (fun _=>0)) //activeSlotKeep τ l s z} where
  toFun z:=⟨activeSlotInclusion τ l s z,activeSlotInclusion_keep τ l s z⟩
  invFun z:=⟨z.val.1,⟨z.val.2.val,by rw [activeSlotKeep_degree τ l s z.val z.property];exact z.val.2.isLt⟩⟩
  left_inv z:=freeSlot_ext _ _ rfl rfl
  right_inv z:=Subtype.ext (freeSlot_ext _ _ rfl rfl)

 omit [Fintype I] in
 theorem sourceAngularMatching_root (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : I) (u : Fin 2) :
    (sourceAngularMatching τ l hshape).val ⟨.inr b,u⟩=⟨.inr b,u.rev⟩:=by
  have h:=sourceAngularMatching_walk_rev τ l hshape b 0 0 u
  change (sourceAngularMatching τ l hshape).val ⟨.inr b,u⟩=⟨.inr b,u.rev⟩ at h
  exact h

omit [Fintype I] in
private theorem angular_root_factor (τ : I→ FramedShape) (l : I→ℕ)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) (b : I) (hz : z.1=.inr b) :
    ((sourceAngularMatching τ l hshape).val z).1=.inr b:=by
  rcases z with ⟨f,u⟩
  change f=.inr b at hz
  subst f
  exact congrArg Sigma.fst (sourceAngularMatching_root τ l hshape b u)

 omit [Fintype I] in
 theorem sourceAngularMatching_keep (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    activeSlotKeep τ l s ((sourceAngularMatching τ l hshape).val z)↔activeSlotKeep τ l s z:=by
  constructor
  · intro h b hb
    exact h b (angular_root_factor τ l hshape z b hb)
  · intro h b hb
    have hh:=angular_root_factor τ l hshape ((sourceAngularMatching τ l hshape).val z) b hb
    rw [(sourceAngularMatching τ l hshape).property.1] at hh
    exact h b hh

noncomputable def mixedAngularMate (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (z : GlobalSlots (sectorDegree τ l s)) : GlobalSlots (sectorDegree τ l s):=
  (activeSlotEquiv τ l s).symm
    ⟨(sourceAngularMatching τ l hshape).val (activeSlotInclusion τ l s z),
      (sourceAngularMatching_keep τ l s hshape _).mpr (activeSlotInclusion_keep τ l s z)⟩

 omit [Fintype I] in
 theorem activeSlotInclusion_mixedAngularMate (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (sectorDegree τ l s)) :
    activeSlotInclusion τ l s (mixedAngularMate τ l s hshape z)=
      (sourceAngularMatching τ l hshape).val (activeSlotInclusion τ l s z):=by
  let q : {w : GlobalSlots (sectorDegree τ l (fun _=>0)) //activeSlotKeep τ l s w}:=
    ⟨(sourceAngularMatching τ l hshape).val (activeSlotInclusion τ l s z),
      (sourceAngularMatching_keep τ l s hshape _).mpr (activeSlotInclusion_keep τ l s z)⟩
  have h : (activeSlotEquiv τ l s) ((activeSlotEquiv τ l s).symm q)=q:=
    (activeSlotEquiv τ l s).apply_symm_apply q
  exact congrArg (fun w : {w : GlobalSlots (sectorDegree τ l (fun _=>0)) //activeSlotKeep τ l s w}=>w.val) h

 omit [Fintype I] in
 theorem activeSlotInclusion_injective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) :
    Function.Injective (activeSlotInclusion τ l s):=by
  intro z w h
  exact (activeSlotEquiv τ l s).injective (Subtype.ext h)

 omit [Fintype I] in
 theorem mixedAngularMate_involutive (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Function.Involutive (mixedAngularMate τ l s hshape):=by
  intro z
  apply activeSlotInclusion_injective τ l s
  rw [activeSlotInclusion_mixedAngularMate,activeSlotInclusion_mixedAngularMate,
    (sourceAngularMatching τ l hshape).property.1]

 omit [Fintype I] in
 theorem mixedAngularMate_ne (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (sectorDegree τ l s)) :
    mixedAngularMate τ l s hshape z≠z:=by
  intro h
  have he:=congrArg (activeSlotInclusion τ l s) h
  rw [activeSlotInclusion_mixedAngularMate] at he
  exact (sourceAngularMatching τ l hshape).property.2 _ he

noncomputable def mixedAngularMatching (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : ThreeMatching.Matching (GlobalSlots (sectorDegree τ l s)):=
  ⟨(mixedAngularMate_involutive τ l s hshape).toPerm (mixedAngularMate τ l s hshape),
    mixedAngularMate_involutive τ l s hshape,mixedAngularMate_ne τ l s hshape⟩

 omit [Fintype I] in
 theorem mixedAngularMatching_row (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (sectorDegree τ l s)) :
    factorRow τ l ((mixedAngularMatching τ l s hshape).val z).1=factorRow τ l z.1:=by
  have h:=congrArg (fun z : GlobalSlots (sectorDegree τ l (fun _=>0))=>factorRow τ l z.1)
    (activeSlotInclusion_mixedAngularMate τ l s hshape z)
  exact h.trans (sourceAngularMatching_row τ l hshape (activeSlotInclusion τ l s z))

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `angular_no_common` -/

section

/-! An actual colored Gaussian mate cannot be an angular mate in any
scalar output sector. Equal angular columns force true H₂ factors on
both sides; their original common row then forces the same Hermite
factor, contrary to the actual Wick color constraint. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport
variable {I : Type} [Fintype I] {d m : ℕ}

 theorem mixedAngular_no_common_mate
    (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d) (W : SchurSourceProductPairing τ l S C A D x)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2)
    (z : GlobalSlots (sectorDegree τ l (fun b=>(x b).1))) :
    W.val.val z≠(mixedAngularMatching τ l (fun b=>(x b).1) hshape).val z:=by
  intro he
  let s:=fun b=>(x b).1
  let X:=fun b=>(x b).2
  let y:=activeSlotInclusion τ l s z
  have hm : (W.val.val z).1=((sourceAngularMatching τ l hshape).val y).1:=by
    have h:=activeSlotInclusion_mixedAngularMate τ l s hshape z
    change activeSlotInclusion τ l s ((mixedAngularMatching τ l s hshape).val z)=_ at h
    rw [←he] at h
    exact congrArg Sigma.fst h
  have hn : circleLabel τ l C D x (factorCircle τ l (W.val.val z).1)=
      circleLabel τ l C D x (factorCircle τ l z.1):=
    (congrArg Prod.snd (labels_factor τ l S C A D x (W.val.val z).1)).trans
      ((congrArg Prod.snd (W.property z)).trans
        (congrArg Prod.snd (labels_factor τ l S C A D x z.1)).symm)
  rw [hm] at hn
  change circleLabel τ l C D (fun b=>(0,X b))
    (factorCircle τ l ((sourceAngularMatching τ l hshape).val y).1)=
      circleLabel τ l C D (fun b=>(0,X b)) (factorCircle τ l y.1) at hn
  have hy:=equal_angular_columns_forces_degree_two τ l S C A D X hshape hD y hn
  have hTy:=equal_angular_columns_forces_degree_two τ l S C A D X hshape hD
    ((sourceAngularMatching τ l hshape).val y) (by
      rw [(sourceAngularMatching τ l hshape).property.1]
      exact hn.symm)
  have hf:=sectorDegree_two_factorRow_injective τ l hshape
    ((sourceAngularMatching τ l hshape).val y).1 y.1 hTy hy (sourceAngularMatching_row τ l hshape y)
  exact W.val.property.2 z (hm.trans hf)

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `angular_faces` -/

section

/-! Genuine angular face owners in all scalar sectors. Only an inactive
output owner's two absent slots are removed; its empty physical circle
remains accounted for by the explicit inactive-copy count. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {I : Type} [Fintype I]

def angularOwnerKeep (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (o : AngularFaceOwner τ l) : Prop:=
  match o.2 with
  | .inl _=>True
  | .inr (.inl _)=>True
  | .inr (.inr _)=>s o.1=0

omit [Fintype I] in
abbrev MixedAngularFaceOwner (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) :=
  {o : AngularFaceOwner τ l //angularOwnerKeep τ l s o}

 omit [Fintype I] in
 theorem slotAngularFaceOwner_keep_iff (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (z : GlobalSlots (sectorDegree τ l (fun _=>0))) :
    angularOwnerKeep τ l s (slotAngularFaceOwner τ l hshape z)↔activeSlotKeep τ l s z:=by
  rcases z with ⟨f,u⟩
  cases f with
  | inl f=>
    rcases f with ⟨b,f⟩
    cases f with
    | inl f=>
      cases f <;> simp [angularOwnerKeep,slotAngularFaceOwner,physicalAngularFaceOwner,
        factorCircle,activeSlotKeep]
    | inr f=>
      simp [angularOwnerKeep,slotAngularFaceOwner,physicalAngularFaceOwner,factorCircle,activeSlotKeep]
  | inr b=>
    simp [angularOwnerKeep,slotAngularFaceOwner,physicalAngularFaceOwner,factorCircle,activeSlotKeep]

noncomputable def inactiveAngularOwnerEquiv (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) :
    {b : I //s b≠0}≃{o : AngularFaceOwner τ l //¬angularOwnerKeep τ l s o} where
  toFun b:=⟨⟨b.val,.inr (.inr ())⟩,b.property⟩
  invFun o:=⟨o.val.1,by
    intro h
    apply o.property
    rcases o with ⟨⟨b,o⟩,ho⟩
    cases o with
    | inl o=>trivial
    | inr o=>cases o with
      | inl o=>trivial
      | inr o=>exact h⟩
  left_inv b:=Subtype.ext rfl
  right_inv o:=by
    apply Subtype.ext
    rcases o with ⟨⟨b,o⟩,ho⟩
    cases o with
    | inl o=>exact False.elim (ho True.intro)
    | inr o=>cases o with
      | inl o=>exact False.elim (ho True.intro)
      | inr o=>cases o;rfl

 theorem mixedAngularFaceOwner_card_add_inactive (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) :
    Nat.card (MixedAngularFaceOwner τ l s)+Nat.card {b : I //s b≠0}=
      Nat.card (Row τ l)+Fintype.card I:=by
  have h:=Nat.card_congr (Equiv.sumCompl (angularOwnerKeep τ l s))
  rw [Nat.card_sum,←Nat.card_congr (inactiveAngularOwnerEquiv τ l s),angularFaceOwner_card] at h
  exact h

noncomputable def mixedSlotAngularFaceOwner (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (z : GlobalSlots (sectorDegree τ l s)) : MixedAngularFaceOwner τ l s:=
  ⟨slotAngularFaceOwner τ l hshape (activeSlotInclusion τ l s z),
    (slotAngularFaceOwner_keep_iff τ l s hshape _).mpr (activeSlotInclusion_keep τ l s z)⟩

 omit [Fintype I] in
 theorem mixedSlotAngularFaceOwner_surjective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Function.Surjective (mixedSlotAngularFaceOwner τ l s hshape):=by
  rintro ⟨o,ho⟩
  obtain ⟨z,hz⟩:=slotAngularFaceOwner_surjective τ l hshape o
  have hk : activeSlotKeep τ l s z:=by
    apply (slotAngularFaceOwner_keep_iff τ l s hshape z).mp
    rw [hz]
    exact ho
  let w:=(activeSlotEquiv τ l s).symm ⟨z,hk⟩
  refine ⟨w,Subtype.ext ?_⟩
  change slotAngularFaceOwner τ l hshape (activeSlotInclusion τ l s w)=o
  have hw : activeSlotInclusion τ l s w=z:=
    congrArg Subtype.val ((activeSlotEquiv τ l s).apply_symm_apply ⟨z,hk⟩)
  rw [hw,hz]

 omit [Fintype I] in
 theorem mixedAngularMatching_faceOwner (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (z : GlobalSlots (sectorDegree τ l s)) :
    mixedSlotAngularFaceOwner τ l s hshape ((mixedAngularMatching τ l s hshape).val z)=
      mixedSlotAngularFaceOwner τ l s hshape z:=by
  apply Subtype.ext
  change slotAngularFaceOwner τ l hshape (activeSlotInclusion τ l s (mixedAngularMate τ l s hshape z))=_
  rw [activeSlotInclusion_mixedAngularMate]
  exact sourceAngularMatching_faceOwner τ l hshape _

noncomputable def mixedAngularPhysicalFaceSetoid (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) : Setoid (GlobalSlots (sectorDegree τ l s)):=
  Setoid.ker (fun z=>factorCircle τ l z.1)⊔matchingSetoid (mixedAngularMatching τ l s hshape)

 omit [Fintype I] in
 theorem mixedAngularPhysicalFaceSetoid_le_owner (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    mixedAngularPhysicalFaceSetoid τ l s hshape≤ Setoid.ker (mixedSlotAngularFaceOwner τ l s hshape):=by
  apply sup_le
  · intro z w h
    apply Subtype.ext
    exact congrArg (physicalAngularFaceOwner τ l hshape) h
  · rintro z w (h|h)
    · exact congrArg (mixedSlotAngularFaceOwner τ l s hshape) h
    · change z=(mixedAngularMatching τ l s hshape).val w at h
      rw [h]
      exact mixedAngularMatching_faceOwner τ l s hshape w

noncomputable def mixedAngularPhysicalFaceOwnerMap (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Quotient (mixedAngularPhysicalFaceSetoid τ l s hshape)→ MixedAngularFaceOwner τ l s:=
  Quotient.lift (mixedSlotAngularFaceOwner τ l s hshape)
    (fun _ _ h=>mixedAngularPhysicalFaceSetoid_le_owner τ l s hshape h)

 theorem mixedAngularPhysicalFace_count_add_inactive_ge_rows_add_copies
    (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card (Row τ l)+Fintype.card I≤
      Nat.card (Quotient (mixedAngularPhysicalFaceSetoid τ l s hshape))+Nat.card {b : I //s b≠0}:=by
  rw [←mixedAngularFaceOwner_card_add_inactive τ l s]
  apply Nat.add_le_add_right
  apply Nat.card_le_card_of_surjective (mixedAngularPhysicalFaceOwnerMap τ l s hshape)
  intro o
  obtain ⟨z,hz⟩:=mixedSlotAngularFaceOwner_surjective τ l s hshape o
  exact ⟨Quotient.mk _ z,hz⟩

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `row_join_euler` -/

section

/-! The actual mixed-sector row-joined Euler ledger. Empty output circles
remain in the full coordinate quotient and the exact original Gaussian
slot count. Their two corrections cancel in the row-joined inequality. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges MatchingFiber
variable {I : Type} [Fintype I]

 theorem inactiveCopy_card_eq_sum (s : I→ Fin 2) :
    Nat.card {b : I //s b≠0}=∑b : I,if s b=0 then 0 else 1:=by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : s b=0 <;> simp [hb]

 theorem mixedOriginalSlots_card_add_inactive (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Nat.card (GlobalSlots (sectorDegree τ l s))+2*Nat.card {b : I //s b≠0}=4*Nat.card (Row τ l):=by
  let x : VerticalDiagonalMixedRootWick.Assignment I 1:=fun b=>(s b,0)
  have hrows (b : I) (q : Fin (τ b).squares) : ∑c : Fin ((τ b).interior+2),(τ b).edge q c=4:=
    degreeFourRows_of_horizontalShape (hshape b) q q.isLt
  have h:=schurSourceProduct_degree_with_constants τ l hrows x
  have hs : Nat.card (GlobalSlots (sectorDegree τ l s))=∑f : Factor τ l,sectorDegree τ l s f:=by
    rw [Nat.card_sigma]
    simp only [Nat.card_fin]
  have hc : schurSourceConstantSectorCount x=Nat.card {b : I //s b≠0}:=
    (inactiveCopy_card_eq_sum s).symm
  have hN : (∑b : I,((τ b).squares+l b+1))=Nat.card (Row τ l):=by
    rw [schurPhysicalRow_card]
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_one]
  change (∑f : Factor τ l,sectorDegree τ l s f)+2*schurSourceConstantSectorCount x=
    4*(∑b : I,((τ b).squares+l b+1)) at h
  rw [←hs,hc,hN] at h
  exact h

 omit [Fintype I] in
 theorem mixedFactorRow_surjective (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    Function.Surjective (fun z : GlobalSlots (sectorDegree τ l s)=>factorRow τ l z.1):=by
  intro r
  cases r with
  | inl r=>
    rcases r with ⟨b,q⟩
    let u:=sourceParentSlotsEquiv (hshape b) q 0
    exact ⟨sourceRawSlot τ l s b q u.val,rfl⟩
  | inr r=>
    rcases r with ⟨b,q⟩
    induction q using Fin.cases with
    | zero=>
      exact ⟨⟨outputNeighborFactor τ l b 0,⟨0,by rw [outputNeighborFactor_degree];omega⟩⟩,
        outputNeighborFactor_row τ l b 0⟩
    | succ q=>exact ⟨freeRowSlot τ l s b q 0,freeRowSlot_row τ l s b q 0⟩

noncomputable def mixedPairComponentCount (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) : ℕ:=
  Nat.card (Quotient (matchingSetoid (rawSlotMatching τ l s P)⊔matchingSetoid (mixedAngularMatching τ l s hshape)))

noncomputable def mixedWholeComponentCount (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) : ℕ:=
  Nat.card (Quotient ((matchingSetoid (rawSlotMatching τ l s P)⊔
    matchingSetoid (mixedPhysicalCircleMatching τ l s hshape))⊔
      Setoid.ker (fun z : GlobalSlots (sectorDegree τ l s)=>factorRow τ l z.1)))

 theorem mixedRowJoin_euler (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    2*Nat.card (Quotient (rowSetoid τ l s P))+Nat.card (Quotient (circleSetoid τ l s P))+
      Nat.card (Quotient (mixedAngularPhysicalFaceSetoid τ l s hshape))≤
      2*Nat.card (Row τ l)+mixedPairComponentCount τ l s hshape P+
        2*mixedWholeComponentCount τ l s hshape P:=by
  let PP:=rawSlotMatching τ l s P
  let Q:=mixedPhysicalCircleMatching τ l s hshape
  let T:=mixedAngularMatching τ l s hshape
  let U:=Setoid.ker (fun z : GlobalSlots (sectorDegree τ l s)=>factorRow τ l z.1)
  have hr:=rowFiberQuotient_card PP T (fun z : GlobalSlots (sectorDegree τ l s)=>factorRow τ l z.1)
    (mixedFactorRow_surjective τ l s hshape) (mixedAngularMatching_row τ l s hshape)
  rw [rawSlotMatching_row_imageSetoid] at hr
  change Nat.card (Quotient (pairSetoid PP T⊔U))=Nat.card (Quotient (rowSetoid τ l s P)) at hr
  have hTu : matchingSetoid T≤ U:=by
    rintro z w (h|h)
    · exact congrArg (fun z : GlobalSlots (sectorDegree τ l s)=>factorRow τ l z.1) h
    · rw [h]
      exact mixedAngularMatching_row τ l s hshape w
  have hG : ((pairSetoid PP T⊔matchingSetoid Q)⊔U)=((matchingSetoid PP⊔matchingSetoid Q)⊔U):=by
    change (((matchingSetoid PP⊔matchingSetoid T)⊔matchingSetoid Q)⊔U)=_
    calc
      _=(matchingSetoid PP⊔matchingSetoid Q)⊔(matchingSetoid T⊔U):=by ac_rfl
      _=_:=by rw [sup_of_le_right hTu]
  have hQT : pairSetoid Q T=mixedAngularPhysicalFaceSetoid τ l s hshape:=by
    change matchingSetoid (mixedPhysicalCircleMatching τ l s hshape)⊔matchingSetoid T=_
    rw [mixedPhysicalCircleMatching_setoid_eq]
    rfl
  have he:=ThreeMatching.row_join_euler PP Q T U
  rw [hr,hQT,hG] at he
  have hc:=mixedPhysicalCircle_matching_join_card τ l s hshape P
  change Nat.card (Quotient (circleSetoid τ l s P))=
    Nat.card (Quotient (pairSetoid PP Q))+Nat.card {b : I //s b≠0} at hc
  have hs:=mixedOriginalSlots_card_add_inactive τ l s hshape
  change 2*Nat.card (Quotient (rowSetoid τ l s P))+Nat.card (Quotient (pairSetoid PP Q))+
    Nat.card (Quotient (mixedAngularPhysicalFaceSetoid τ l s hshape))≤
      Nat.card (GlobalSlots (sectorDegree τ l s))/2+mixedPairComponentCount τ l s hshape P+
        2*mixedWholeComponentCount τ l s hshape P at he
  omega

noncomputable def mixedRawDimensionDeficit (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) : ℤ:=
  2*(Nat.card (Row τ l) : ℤ)-2*(Nat.card (Quotient (rowSetoid τ l s P)) : ℤ)-
    (Nat.card (Quotient (circleSetoid τ l s P)) : ℤ)

noncomputable def mixedPairSlackTwice (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) : ℤ:=
  2*(Nat.card (Row τ l) : ℤ)-(Nat.card {b : I //s b≠0} : ℤ)-
    2*(mixedPairComponentCount τ l s hshape P : ℤ)

 theorem mixedRawDimensionDeficit_angular_charge (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (P : RawPairing τ l s) :
    2*mixedRawDimensionDeficit τ l s P≥
      2*(Fintype.card I : ℤ)-(Nat.card {b : I //s b≠0} : ℤ)+mixedPairSlackTwice τ l s hshape P-
        4*(mixedWholeComponentCount τ l s hshape P : ℤ):=by
  have he:=mixedRowJoin_euler τ l s hshape P
  have hf:=mixedAngularPhysicalFace_count_add_inactive_ge_rows_add_copies τ l s hshape
  unfold mixedRawDimensionDeficit mixedPairSlackTwice
  omega

 theorem mixedPairSlackTwice_nonneg {d m : ℕ} (τ : I→ FramedShape) (l : I→ℕ)
    (S : ∀b,Fin (τ b).squares ↪ Fin m) (C : ∀b,Fin ((τ b).interior+2)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d)
    (x : VerticalDiagonalMixedRootWick.Assignment I d) (W : SchurSourceProductPairing τ l S C A D x)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hD : ∀b e,(D b e).1≠(D b e).2) :
    0 ≤ mixedPairSlackTwice τ l (fun b=>(x b).1) hshape W.val:=by
  have he:=four_mul_matching_join_classes_le_slots (rawSlotMatching τ l (fun b=>(x b).1) W.val)
    (mixedAngularMatching τ l (fun b=>(x b).1) hshape)
      (mixedAngular_no_common_mate τ l S C A D x W hshape hD)
  have hs:=mixedOriginalSlots_card_add_inactive τ l (fun b=>(x b).1) hshape
  unfold mixedPairSlackTwice mixedPairComponentCount
  dsimp only at he hs ⊢
  omega

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
