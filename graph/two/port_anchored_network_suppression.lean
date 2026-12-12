import graph.two.slot_row_mate_recovery
import graph.vertical.initial.sparse_original_edges

/-! # Actual suppression of two-port rows onto the original anchor ports

Every nonanchor row has exactly two original angle ports. The coordinates
are constructed from those literal fibers. The retained matching is then
the computed successive two-port contraction, and its exact partner record
recovers the original matching. No terminal matching is supplied.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AnchoredNetwork
open MatchingFiber FiniteIncidence InitialRootedWick.RootSkeleton
variable {X R : Type} [Fintype X] [Fintype R]
abbrev RootPort (f : X→ R) (B : Finset R):={x : X //f x∈B}
abbrev InteriorRow (B : Finset R):={r : R //r∉B}

noncomputable def rowChart (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (r : InteriorRow B) :
    {x : X //f x=r.val}≃Bool:=
  Fintype.equivOfCardEq (by
    rw [←Nat.card_eq_fintype_card,h r.val r.property]
    decide)

omit [Fintype R] in
private theorem rowChart_port_transport (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (r s : InteriorRow B) (he : r=s)
    (x : X) (hx : f x=r.val) (hy : f x=s.val) :
    rowChart f B h r ⟨x,hx⟩=rowChart f B h s ⟨x,hy⟩:=by
  cases he
  rfl

noncomputable def split (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) : X≃RootPort f B⊕(InteriorRow B×Bool) where
  toFun x:=if hx : f x∈B then Sum.inl ⟨x,hx⟩ else
    Sum.inr (⟨f x,hx⟩,rowChart f B h ⟨f x,hx⟩ ⟨x,rfl⟩)
  invFun z:=match z with
    | Sum.inl x=>x.val
    | Sum.inr (r,u)=>((rowChart f B h r).symm u).val
  left_inv x:=by
    by_cases hx : f x∈B
    · simp only [dite_eq_left hx]
    · simp only [dite_eq_right hx]
      exact congrArg Subtype.val ((rowChart f B h ⟨f x,hx⟩).symm_apply_apply ⟨x,rfl⟩)
  right_inv z:=by
    cases z with
    | inl x=>simp only [dite_eq_left x.property]
    | inr z=>
      rcases z with ⟨r,u⟩
      have hr:=((rowChart f B h r).symm u).property
      have hn : f ((rowChart f B h r).symm u).val∉B:=hr.symm ▸ r.property
      simp only [dite_eq_right hn]
      apply congrArg Sum.inr
      apply Prod.ext
      · exact Subtype.ext hr
      · have he : (⟨f ((rowChart f B h r).symm u).val,hn⟩ : InteriorRow B)=r:=Subtype.ext hr
        exact (rowChart_port_transport f B h _ r he _ rfl hr).trans
          ((rowChart f B h r).apply_symm_apply u)

 omit [Fintype R] in
 theorem split_root (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (x : RootPort f B) :
    split f B h x.val=Sum.inl x:=dite_eq_left x.property

 omit [Fintype R] in
 theorem split_symm_root (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (x : RootPort f B) :
    (split f B h).symm (Sum.inl x)=x.val:=rfl

 omit [Fintype R] in
 theorem split_symm_internal_row (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (r : InteriorRow B) (u : Bool) :
    f ((split f B h).symm (Sum.inr (r,u)))=r.val:=((rowChart f B h r).symm u).property

noncomputable def order (B : Finset R) : InteriorRow B≃Fin (Fintype.card (InteriorRow B)):=Fintype.equivFin _

noncomputable def coordinates (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) :
    X≃IteratedSlots (RootPort f B) (Fintype.card (InteriorRow B)):=
  (split f B h).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (order B) (Equiv.refl Bool))).trans
    (iteratedSlotsEquiv (RootPort f B) (Fintype.card (InteriorRow B))).symm)

 theorem coordinates_root (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (x : RootPort f B) :
    coordinates f B h x.val=rootInclusion (RootPort f B) (Fintype.card (InteriorRow B)) x:=by
  apply (iteratedSlotsEquiv (RootPort f B) _).injective
  simp only [coordinates,Equiv.trans_apply,Equiv.apply_symm_apply,split_root,
    Equiv.sumCongr_apply,Sum.map_inl,Equiv.refl_apply,iteratedSlotsEquiv_rootInclusion]

 theorem coordinates_internal (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (r : InteriorRow B) (u : Bool) :
    coordinates f B h ((split f B h).symm (Sum.inr (r,u)))=
      fixedPrunedSlot (RootPort f B) (Fintype.card (InteriorRow B)) (order B r) u:=by
  apply (iteratedSlotsEquiv (RootPort f B) _).injective
  simp only [coordinates,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.sumCongr_apply,
    Sum.map_inr,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,fixedPrunedSlot]

noncomputable def normalized (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (P : Wick.Pairing (id : X→ X)) :
    PlainMatching (IteratedSlots (RootPort f B) (Fintype.card (InteriorRow B))):=
  plainMatchingEquiv (coordinates f B h) P

noncomputable def terminal (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (P : Wick.Pairing (id : X→ X)) :
    PlainMatching (RootPort f B):=
  prunedRootMatching (RootPort f B) (Fintype.card (InteriorRow B)) (normalized f B h P)

noncomputable def partners (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (P : Wick.Pairing (id : X→ X)) :
    PruningPartners (RootPort f B) (Fintype.card (InteriorRow B)):=
  pruningPartners (RootPort f B) (Fintype.card (InteriorRow B)) (normalized f B h P)

 theorem terminal_partners_injective (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) :
    Function.Injective (fun P : Wick.Pairing (id : X→ X)=>(terminal f B h P,partners f B h P)):=by
  intro P G he
  have hn : normalized f B h P=normalized f B h G:=
    pruningPartners_and_root_injective (RootPort f B) (Fintype.card (InteriorRow B))
      (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
  apply Subtype.ext
  apply Equiv.ext
  intro x
  have hm:=congrArg (fun Q : PlainMatching (IteratedSlots (RootPort f B) (Fintype.card (InteriorRow B)))=>
    Q.val (coordinates f B h x)) hn
  have hm' : coordinates f B h (P.val x)=coordinates f B h (G.val x):=
    (plainMatchingEquiv_apply (coordinates f B h) P x).symm.trans
      (hm.trans (plainMatchingEquiv_apply (coordinates f B h) G x))
  exact (coordinates f B h).injective hm' 

noncomputable def iteratedRow (f : X→ R) (B : Finset R)
    (z : IteratedSlots (RootPort f B) (Fintype.card (InteriorRow B))) : R:=
  Sum.elim (fun x : RootPort f B=>f x.val)
    (fun a : Fin (Fintype.card (InteriorRow B))×Bool=>((order B).symm a.1).val)
    (iteratedSlotsEquiv (RootPort f B) (Fintype.card (InteriorRow B)) z)

 theorem iteratedRow_coordinates (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (x : X) :
    iteratedRow f B (coordinates f B h x)=f x:=by
  obtain ⟨z,rfl⟩:=(split f B h).symm.surjective x
  cases z with
  | inl x=>
    simp only [split_symm_root,coordinates_root,iteratedRow,iteratedSlotsEquiv_rootInclusion,Sum.elim_inl]
  | inr z=>
    rcases z with ⟨r,u⟩
    rw [coordinates_internal]
    simp only [iteratedRow,fixedPrunedSlot,Equiv.apply_symm_apply,Sum.elim_inr,Equiv.symm_apply_apply]
    exact (split_symm_internal_row f B h r u).symm

 theorem terminal_preserves_original_class (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (P : Wick.Pairing (id : X→ X)) (x : RootPort f B) :
    (imageSetoid P f).r (f ((terminal f B h P).val x).val) (f x.val):=by
  let L : IteratedSlots (RootPort f B) (Fintype.card (InteriorRow B))→ Quotient (imageSetoid P f):=
    fun z=>Quotient.mk _ (iteratedRow f B z)
  have hP (z) : L ((normalized f B h P).val z)=L z:=by
    obtain ⟨y,rfl⟩:=(coordinates f B h).surjective z
    rw [show (normalized f B h P).val (coordinates f B h y)=coordinates f B h (P.val y) from
      plainMatchingEquiv_apply _ _ y]
    change Quotient.mk (imageSetoid P f) (iteratedRow f B (coordinates f B h (P.val y)))=
      Quotient.mk (imageSetoid P f) (iteratedRow f B (coordinates f B h y))
    rw [iteratedRow_coordinates,iteratedRow_coordinates]
    exact Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge y))
  have hQ : FixedPairConstant (RootPort f B) (Fintype.card (InteriorRow B)) L:=by
    have he : L=(fun z=>Sum.elim
        (fun x : RootPort f B=>Quotient.mk (imageSetoid P f) (f x.val))
        (fun a : Fin (Fintype.card (InteriorRow B))×Bool=>Quotient.mk _ ((order B).symm a.1).val)
        (iteratedSlotsEquiv (RootPort f B) (Fintype.card (InteriorRow B)) z)):=by
      funext z
      dsimp only [L,iteratedRow]
      cases iteratedSlotsEquiv (RootPort f B) (Fintype.card (InteriorRow B)) z <;>rfl
    rw [he]
    exact fixedPairConstant_coordinateLabel (RootPort f B)
      (fun x : RootPort f B=>Quotient.mk (imageSetoid P f) (f x.val)) _
      (fun i=>Quotient.mk _ ((order B).symm i).val)
  have hh:=prunedRootMatching_preserves_label (RootPort f B) _ (normalized f B h P) L hP hQ x
  apply Quotient.exact
  simpa only [L,iteratedRow,iteratedSlotsEquiv_rootInclusion,Sum.elim_inl,terminal] using hh

noncomputable def terminalRowLabel (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (P : Wick.Pairing (id : X→ X)) (x : RootPort f B) :
    Quotient (imageSetoid (terminal f B h P) (fun x : RootPort f B=>f x.val)):=Quotient.mk _ (f x.val)

 theorem terminalRowLabel_mate (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (P : Wick.Pairing (id : X→ X)) (x : RootPort f B) :
    terminalRowLabel f B h P ((terminal f B h P).val x)=terminalRowLabel f B h P x:=
  Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge x))

noncomputable def originalRootLabel (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (P : Wick.Pairing (id : X→ X)) (x : X) :
    Option (Quotient (imageSetoid (terminal f B h P) (fun x : RootPort f B=>f x.val))):=
  prunedLabelExtension (RootPort f B) _ (Fintype.card (InteriorRow B)) (normalized f B h P)
    (terminalRowLabel f B h P) (coordinates f B h x)

 theorem originalRootLabel_root (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (P : Wick.Pairing (id : X→ X)) (x : RootPort f B) :
    originalRootLabel f B h P x.val=some (terminalRowLabel f B h P x):=by
  unfold originalRootLabel
  rw [coordinates_root,prunedLabelExtension_root]

 theorem originalRootLabel_mate (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (P : Wick.Pairing (id : X→ X)) (x : X) :
    originalRootLabel f B h P (P.val x)=originalRootLabel f B h P x:=by
  unfold originalRootLabel
  rw [←show (normalized f B h P).val (coordinates f B h x)=coordinates f B h (P.val x) from
    plainMatchingEquiv_apply _ _ x]
  exact prunedLabelExtension_preserves (RootPort f B) _ _ (normalized f B h P)
    (terminalRowLabel f B h P) (terminalRowLabel_mate f B h P) _

 theorem originalRootLabel_internal_bool (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (P : Wick.Pairing (id : X→ X))
    (r : InteriorRow B) (u v : Bool) :
    originalRootLabel f B h P ((split f B h).symm (Sum.inr (r,u)))=
      originalRootLabel f B h P ((split f B h).symm (Sum.inr (r,v))):=by
  unfold originalRootLabel
  rw [coordinates_internal,coordinates_internal]
  have he:=prunedLabelExtension_internal_bool (RootPort f B) _ _ (normalized f B h P)
    (terminalRowLabel f B h P) (terminalRowLabel_mate f B h P) (order B r) false
  cases u <;> cases v
  · rfl
  · exact he.symm
  · exact he
  · rfl

 theorem originalRootLabel_same_row (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (P : Wick.Pairing (id : X→ X))
    (x y : X) (hxy : f x=f y) : originalRootLabel f B h P x=originalRootLabel f B h P y:=by
  obtain ⟨a,rfl⟩:=(split f B h).symm.surjective x
  obtain ⟨b,rfl⟩:=(split f B h).symm.surjective y
  cases a with
  | inl a=>
    cases b with
    | inl b=>
      rw [split_symm_root,split_symm_root,originalRootLabel_root,originalRootLabel_root]
      exact congrArg (fun r=>some (Quotient.mk
        (imageSetoid (terminal f B h P) (fun x : RootPort f B=>f x.val)) r)) hxy
    | inr b=>
      have he : f a.val=b.1.val:=hxy.trans (split_symm_internal_row f B h b.1 b.2)
      exact False.elim (b.1.property (he ▸ a.property))
  | inr a=>
    cases b with
    | inl b=>
      have he : f b.val=a.1.val:=hxy.symm.trans (split_symm_internal_row f B h a.1 a.2)
      exact False.elim (a.1.property (he ▸ b.property))
    | inr b=>
      rcases a with ⟨r,u⟩
      rcases b with ⟨s,v⟩
      have he : r=s:=Subtype.ext ((split_symm_internal_row f B h r u).symm.trans
        (hxy.trans (split_symm_internal_row f B h s v)))
      subst s
      exact originalRootLabel_internal_bool f B h P r u v

noncomputable def physicalRootLabel (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (P : Wick.Pairing (id : X→ X)) (r : R) :
    Option (Quotient (imageSetoid (terminal f B h P) (fun x : RootPort f B=>f x.val))):=
  if he : ∃x,f x=r then originalRootLabel f B h P (Classical.choose he) else none

 theorem physicalRootLabel_row (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (P : Wick.Pairing (id : X→ X)) (x : X) :
    physicalRootLabel f B h P (f x)=originalRootLabel f B h P x:=by
  unfold physicalRootLabel
  rw [dite_eq_left (show ∃y,f y=f x from ⟨x,rfl⟩)]
  exact originalRootLabel_same_row f B h P _ x (Classical.choose_spec (show ∃y,f y=f x from ⟨x,rfl⟩))

 theorem sourceSetoid_le_physicalRootLabel (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (P : Wick.Pairing (id : X→ X)) :
    imageSetoid P f≤ Setoid.ker (physicalRootLabel f B h P):=by
  apply Setoid.eqvGen_le
  intro a b hgen
  cases hgen with
  | edge x=>
    change physicalRootLabel f B h P (f (P.val x))=physicalRootLabel f B h P (f x)
    rw [physicalRootLabel_row,physicalRootLabel_row]
    exact originalRootLabel_mate f B h P x

/-- The computed terminal row relation is exactly the literal original relation at root ports. -/
 theorem root_component_iff (f : X→ R) (B : Finset R)
    (h : ∀r,r∉B→ Nat.card {x : X //f x=r}=2) (P : Wick.Pairing (id : X→ X)) (x y : RootPort f B) :
    (imageSetoid (terminal f B h P) (fun x : RootPort f B=>f x.val)).r (f x.val) (f y.val) ↔
      (imageSetoid P f).r (f x.val) (f y.val):=by
  constructor
  · apply (show imageSetoid (terminal f B h P) (fun x : RootPort f B=>f x.val)≤ imageSetoid P f from ?_)
    apply Setoid.eqvGen_le
    intro a b hgen
    cases hgen with
    | edge z=>exact terminal_preserves_original_class f B h P z
  · intro hgen
    have he:=sourceSetoid_le_physicalRootLabel f B h P hgen
    change physicalRootLabel f B h P (f x.val)=physicalRootLabel f B h P (f y.val) at he
    rw [physicalRootLabel_row,physicalRootLabel_row,originalRootLabel_root,originalRootLabel_root] at he
    exact Quotient.exact (Option.some.inj he)

end EllipsoidFitting.Graph.MatchingEdges.AnchoredNetwork
