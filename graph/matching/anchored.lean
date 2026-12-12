import graph.two.slot_row_mate_recovery
import graph.two.port_anchored

/-!
# Anchored

This module collects the following parts, each in its own section:

- `anchored_row_restriction`: Literal matching restriction to the actual anchored row union
- `anchored_subset_seed`: The exact original row subset seed with arbitrary root fibers
- `anchored_subset_alphabet`: Uniform exception-width alphabet for the unordered anchored subset
-/

/-! ## `anchored_row_restriction` -/

section

/-! # Literal matching restriction to the actual anchored row union

The matching is the existing closedFiberMatching on the original
membership label, transported to the literal original-slot subtype.
Closure for the anchored union is derived from the generated row edge.
All row fibers and original mate values are retained exactly.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.RowRestriction
open MatchingFiber FiniteIncidence InitialRootedWick.RootSkeleton QuotientAnchorLedger
variable {X R : Type} [Fintype X] [Fintype R]

abbrev Slots (f : X→ R) (H : Finset R):={x : X//f x∈H}
def ClosedRows (P : Wick.Pairing (id : X→ X)) (f : X→ R) (H : Finset R) : Prop:=
  ∀x,f x∈H→ f (P.val x)∈H

 omit [Fintype X] [Fintype R] in
 theorem membership_mate_iff (P : Wick.Pairing (id : X→ X)) (f : X→ R) (H : Finset R)
    (hP : ClosedRows P f H) (x : X) : f (P.val x)∈H ↔ f x∈H:=by
  constructor
  · intro hx
    have h:=hP (P.val x) hx
    simpa only [P.property.1] using h
  · exact hP x

private def maskEquiv (f : X→ R) (H : Finset R) : {x : X//(f x∈H)=True}≃Slots f H where
  toFun x:=⟨x.val,of_eq_true x.property⟩
  invFun x:=⟨x.val,eq_true x.property⟩
  left_inv x:=by apply Subtype.ext;rfl
  right_inv x:=by apply Subtype.ext;rfl

noncomputable def matching (P : Wick.Pairing (id : X→ X)) (f : X→ R) (H : Finset R)
    (hP : ClosedRows P f H) : Wick.Pairing (id : Slots f H→ Slots f H):=
  plainMatchingEquiv (maskEquiv f H)
    (closedFiberMatching P (fun x=> f x∈H) (fun x=> propext (membership_mate_iff P f H hP x)) True)

 omit [Fintype X] [Fintype R] in
 theorem matching_val (P : Wick.Pairing (id : X→ X)) (f : X→ R) (H : Finset R)
    (hP : ClosedRows P f H) (x : Slots f H) : ((matching P f H hP).val x).val=P.val x.val:=rfl

noncomputable def row (f : X→ R) (H : Finset R) (x : Slots f H) : H:=⟨f x.val,x.property⟩

noncomputable def rowFiberEquiv (f : X→ R) (H : Finset R) (r : H) :
    {x : Slots f H//row f H x=r}≃{x : X//f x=r.val} where
  toFun x:=⟨x.val.val,congrArg Subtype.val x.property⟩
  invFun x:=⟨⟨x.val,x.property.symm ▸ r.property⟩,Subtype.ext x.property⟩
  left_inv x:=by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv x:=by apply Subtype.ext;rfl

 omit [Fintype X] [Fintype R] in
 theorem row_fiber_card (f : X→ R) (H : Finset R) (r : H) :
    Nat.card {x : Slots f H//row f H x=r}=Nat.card {x : X//f x=r.val}:=
  Nat.card_congr (rowFiberEquiv f H r)

private noncomputable def classLabel (P : Wick.Pairing (id : X→ X)) (f : X→ R) (H : Finset R)
    (hP : ClosedRows P f H) (r : R) :
    Option (Quotient (imageSetoid (matching P f H hP) (row f H))):=
  if hr : r∈H then some (Quotient.mk _ ⟨r,hr⟩) else none

omit [Fintype X] [Fintype R] in
private theorem classLabel_row (P : Wick.Pairing (id : X→ X)) (f : X→ R) (H : Finset R)
    (hP : ClosedRows P f H) (r : H) :
    classLabel P f H hP r.val=some (Quotient.mk _ r):=dite_eq_left r.property

 omit [Fintype X] [Fintype R] in
 theorem row_setoid_eq_comap (P : Wick.Pairing (id : X→ X)) (f : X→ R) (H : Finset R)
    (hP : ClosedRows P f H) : imageSetoid (matching P f H hP) (row f H)=
      Setoid.comap (Subtype.val : H→ R) (imageSetoid P f):=by
  have hlabel : imageSetoid P f≤ Setoid.ker (classLabel P f H hP):=by
    apply Setoid.eqvGen_le
    intro a b hg
    cases hg with
    | edge x=>
      change classLabel P f H hP (f (P.val x))=classLabel P f H hP (f x)
      by_cases hx : f x∈H
      · have hp:=hP x hx
        have hl := classLabel_row P f H hP (⟨f (P.val x),hp⟩ : H)
        have hr := classLabel_row P f H hP (⟨f x,hx⟩ : H)
        have hrel : (imageSetoid (matching P f H hP) (row f H)).r
            (⟨f (P.val x),hp⟩ : H) (⟨f x,hx⟩ : H) :=
          Relation.EqvGen.rel _ _ (EdgeStep.edge (⟨x,hx⟩ : Slots f H))
        exact hl.trans ((congrArg some (Quotient.sound hrel)).trans hr.symm)
      · have hp : f (P.val x)∉H:=fun h=> hx ((membership_mate_iff P f H hP x).mp h)
        have hl : classLabel P f H hP (f (P.val x))=none := dite_eq_right hp
        have hr : classLabel P f H hP (f x)=none := dite_eq_right hx
        exact hl.trans hr.symm
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b hg
    cases hg with
    | edge x=> exact Relation.EqvGen.rel _ _ (EdgeStep.edge x.val)
  · intro a b hg
    have he:=hlabel hg
    change classLabel P f H hP a.val=classLabel P f H hP b.val at he
    rw [classLabel_row,classLabel_row] at he
    exact Quotient.exact (Option.some.inj he)

 omit [Fintype X] in
 theorem anchoredSupport_closed (P : Wick.Pairing (id : X→ X)) (f : X→ R) (B : Finset R) :
    ClosedRows P f (anchoredSupport (imageSetoid P f) B):=by
  intro x hx
  obtain ⟨b,hb,hxb⟩:=(mem_anchoredSupport_iff (imageSetoid P f) B (f x)).mp hx
  exact (mem_anchoredSupport_iff _ B _).mpr ⟨b,hb,
    (imageSetoid P f).trans (Relation.EqvGen.rel _ _ (EdgeStep.edge x)) hxb⟩

 omit [Fintype X] [Fintype R] in
 theorem closed_of_row_preserving (T : Wick.Pairing (id : X→ X)) (f : X→ R) (H : Finset R)
    (hT : ∀x,f (T.val x)=f x) : ClosedRows T f H:=by
  intro x hx
  rw [hT]
  exact hx

 omit [Fintype X] [Fintype R] in
 theorem angular_commute (P T : Wick.Pairing (id : X→ X)) (f : X→ R) (H : Finset R)
    (hP : ClosedRows P f H) (hT : ClosedRows T f H)
    (hc : ∀x,P.val (T.val x)=T.val (P.val x)) (x : Slots f H) :
    (matching P f H hP).val ((matching T f H hT).val x)=
      (matching T f H hT).val ((matching P f H hP).val x):=by
  apply Subtype.ext
  change P.val (T.val x.val)=T.val (P.val x.val)
  exact hc x.val

 omit [Fintype X] [Fintype R] in
 theorem no_common_mate (P T : Wick.Pairing (id : X→ X)) (f : X→ R) (H : Finset R)
    (hP : ClosedRows P f H) (hT : ClosedRows T f H)
    (hn : ∀x,P.val x≠T.val x) (x : Slots f H) :
    (matching P f H hP).val x≠(matching T f H hT).val x:=by
  intro he
  exact hn x.val (congrArg Subtype.val he)

 omit [Fintype X] [Fintype R] in
 theorem agreement_recovers_original_mates (P G : Wick.Pairing (id : X→ X)) (f : X→ R) (H : Finset R)
    (hP : ClosedRows P f H) (hG : ClosedRows G f H)
    (he : matching P f H hP=matching G f H hG) (x : X) (hx : f x∈H) : P.val x=G.val x:=by
  exact congrArg (fun M : Wick.Pairing (id : Slots f H→ Slots f H)=>((M.val ⟨x,hx⟩).val)) he

end EllipsoidFitting.Graph.MatchingEdges.RowRestriction

end

/-! ## `anchored_subset_seed` -/

section

/-! # The exact original row subset seed with arbitrary root fibers

The selected root carrier is only a subtype reindexing of the original
roots. The restricted matching retains the original row kernel, even
at empty root labels. This supplies a literal finite seed and mate replay
for the fixed-mask source geometry.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AnchoredSubset
open MatchingFiber FiniteIncidence InitialRootedWick.RootSkeleton
variable {X R : Type} [Fintype X] [Fintype R]

omit [Fintype R] in
noncomputable def selectedRoots (B H : Finset R) : Finset H:=Finset.univ.filter (fun r=>r.val∈B)
 omit [Fintype R] in
 theorem mem_selectedRoots (B H : Finset R) (r : H) : r∈selectedRoots B H ↔ r.val∈B:=by
  simp only [selectedRoots,Finset.mem_filter,Finset.mem_univ,true_and]
noncomputable def selectedRootEquiv (B H : Finset R) (hH : B⊆H) : selectedRoots B H≃B where
  toFun r:=⟨r.val.val,(mem_selectedRoots B H r.val).mp r.property⟩
  invFun r:=⟨⟨r.val,hH r.property⟩,(mem_selectedRoots B H _).mpr r.property⟩
  left_inv r:=by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv r:=by apply Subtype.ext;rfl
 omit [Fintype R] in
 theorem selectedRoots_card (B H : Finset R) (hH : B⊆H) : (selectedRoots B H).card=B.card:=by
  have h:=Nat.card_congr (selectedRootEquiv B H hH)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using h
 omit [Fintype R] in
 theorem selectedInterior_card (B H : Finset R) (hH : B⊆H) (M : ℕ) (hM : H.card=B.card+M) :
    Fintype.card (AnchoredNetwork.InteriorRow (selectedRoots B H))=M:=by
  change Fintype.card {r : H//¬r∈selectedRoots B H}=M
  simp only [Fintype.card_subtype_compl,Fintype.card_coe]
  rw [selectedRoots_card B H hH,hM]
  omega

noncomputable def rootQuotientEquiv (P : Wick.Pairing (id : X→ X)) (f : X→ R)
    (B H : Finset R) (hH : B⊆H) (hP : RowRestriction.ClosedRows P f H) :
    Quotient (Setoid.comap (Subtype.val : selectedRoots B H→ H)
      (imageSetoid (RowRestriction.matching P f H hP) (RowRestriction.row f H)))≃
    Quotient (Setoid.comap (Subtype.val : B→ R) (imageSetoid P f)) where
  toFun:=Quotient.map (selectedRootEquiv B H hH) (by
    intro a b hab
    change (imageSetoid (RowRestriction.matching P f H hP) (RowRestriction.row f H)).r a.val b.val at hab
    change (imageSetoid P f).r a.val.val b.val.val
    have he:=congrArg (fun s : Setoid H=>s.r a.val b.val) (RowRestriction.row_setoid_eq_comap P f H hP)
    have hh : (Setoid.comap (Subtype.val : H→ R) (imageSetoid P f)).r a.val b.val:=he ▸ hab
    exact hh)
  invFun:=Quotient.map (selectedRootEquiv B H hH).symm (by
    intro a b hab
    change (imageSetoid P f).r a.val b.val at hab
    change (imageSetoid (RowRestriction.matching P f H hP) (RowRestriction.row f H)).r
      ((selectedRootEquiv B H hH).symm a).val ((selectedRootEquiv B H hH).symm b).val
    have he:=congrArg (fun s : Setoid H=>s.r ((selectedRootEquiv B H hH).symm a).val
      ((selectedRootEquiv B H hH).symm b).val) (RowRestriction.row_setoid_eq_comap P f H hP)
    exact he.symm ▸ hab)
  left_inv:=by
    intro C
    induction C using Quotient.inductionOn with
    | h a=>exact congrArg (Quotient.mk _) ((selectedRootEquiv B H hH).symm_apply_apply a)
  right_inv:=by
    intro C
    induction C using Quotient.inductionOn with
    | h a=>exact congrArg (Quotient.mk _) ((selectedRootEquiv B H hH).apply_symm_apply a)

abbrev Family (f : X→ R) (B H : Finset R) (c : ℕ):=
  AnchoredNetwork.AnchoredCubicFamily (RowRestriction.row f H) (selectedRoots B H) c

noncomputable def code (P : Wick.Pairing (id : X→ X)) (f : X→ R)
    (B H : Finset R) (hH : B⊆H) (hP : RowRestriction.ClosedRows P f H)
    (c : ℕ) (hc : Nat.card (Quotient (Setoid.comap (Subtype.val : B→ R) (imageSetoid P f)))=c) :
    Family f B H c:=
  ⟨RowRestriction.matching P f H hP,(Nat.card_congr (rootQuotientEquiv P f B H hH hP)).trans hc⟩

 omit [Fintype X] [Fintype R] in
 theorem code_recovers_original_mates (P U : Wick.Pairing (id : X→ X)) (f : X→ R)
    (B H : Finset R) (hH : B⊆H) (hP : RowRestriction.ClosedRows P f H)
    (hU : RowRestriction.ClosedRows U f H) (c : ℕ)
    (hcP : Nat.card (Quotient (Setoid.comap (Subtype.val : B→ R) (imageSetoid P f)))=c)
    (hcU : Nat.card (Quotient (Setoid.comap (Subtype.val : B→ R) (imageSetoid U f)))=c)
    (he : code P f B H hH hP c hcP=code U f B H hH hU c hcU)
    (x : X) (hx : f x∈H) : P.val x=U.val x:=
  RowRestriction.agreement_recovers_original_mates P U f H hP hU (congrArg Subtype.val he) x hx

 omit [Fintype X] [Fintype R] in
 theorem interior_fiber_card_two (f : X→ R) (B H : Finset R)
    (h2 : ∀r,r∉B→ Nat.card {x : X//f x=r}=2) (r : H) (hr : r∉selectedRoots B H) :
    Nat.card {x : RowRestriction.Slots f H//RowRestriction.row f H x=r}=2:=by
  rw [RowRestriction.row_fiber_card]
  exact h2 r.val (fun hb=>hr ((mem_selectedRoots B H r).mpr hb))

 omit [Fintype X] [Fintype R] in
 theorem root_fiber_card_le_four (f : X→ R) (B H : Finset R)
    (h4 : ∀r,Nat.card {x : X//f x=r}≤4) (r : H) (_hr : r∈selectedRoots B H) :
    Nat.card {x : RowRestriction.Slots f H//RowRestriction.row f H x=r}≤4:=by
  rw [RowRestriction.row_fiber_card]
  exact h4 r.val

noncomputable def paddingDegree (f : X→ R) (B H : Finset R)
    (h4 : ∀r,Nat.card {x : X//f x=r}≤4) :=
  AnchoredNetwork.anchoredPaddingDegree (RowRestriction.row f H) (selectedRoots B H)
    (root_fiber_card_le_four f B H h4)


end EllipsoidFitting.Graph.MatchingEdges.AnchoredSubset

end

/-! ## `anchored_subset_alphabet` -/

section

/-! # Uniform exception-width alphabet for the unordered anchored subset

The padding width and number of added cubic rows are bounded by the
computed noncubic root fibers. The unordered selected row set retains
its factorial denominator. Only one true pruning partner is recorded
per selected nonroot row; endpoint bits use only selected original ports.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.AnchoredSubset
open MatchingFiber FiniteIncidence InitialRootedWick.RootSkeleton
variable {X R : Type} [Fintype X] [Fintype R]

 omit [Fintype R] in
 theorem family_card_le (f : X→ R) (B H : Finset R) (hH : B⊆H)
    (h2 : ∀r,r∉B→ Nat.card {x : X//f x=r}=2)
    (h4 : ∀r,Nat.card {x : X//f x=r}≤4) (hB : 0< B.card)
    (M c : ℕ) (hM : H.card=B.card+M) :
    let d:=paddingDegree f B H h4
    Nat.card (Family f B H c)≤
      ((DegreePadding.width d+1)*(512^(Nat.card (DegreePadding.Row d))*
        (Nat.card (DegreePadding.Row d))^(3*Nat.card (DegreePadding.Row d)/2-2*(c-DegreePadding.width d))))*
      Nat.card (RowRestriction.Slots f H)^M:=by
  have hc:=AnchoredNetwork.anchoredDegreeFamily_card_le (RowRestriction.row f H) (selectedRoots B H)
    (interior_fiber_card_two f B H h2) (root_fiber_card_le_four f B H h4) c
    (by rw [selectedRoots_card B H hH];exact hB)
  have hi : Nat.card (AnchoredNetwork.InteriorRow (selectedRoots B H))=M:=by
    rw [Nat.card_eq_fintype_card]
    exact selectedInterior_card B H hH M hM
  dsimp only at hc ⊢
  simp only [←Nat.card_eq_fintype_card] at hc
  rw [hi] at hc
  unfold Family paddingDegree
  exact hc


noncomputable def noncubicCount (f : X→ R) (B : Finset R) : ℕ:=
  Nat.card {b : B//Nat.card {x : X//f x=b.val}≠3}

noncomputable def selectedNoncubicEquiv (f : X→ R) (B H : Finset R) (hH : B⊆H) :
    {b : selectedRoots B H//Nat.card {x : RowRestriction.Slots f H//RowRestriction.row f H x=b.val}≠3}≃
      {b : B//Nat.card {x : X//f x=b.val}≠3} where
  toFun b:=⟨⟨b.val.val.val,(mem_selectedRoots B H b.val.val).mp b.val.property⟩,by
    have h:=b.property
    rw [RowRestriction.row_fiber_card] at h
    exact h⟩
  invFun b:=⟨⟨⟨b.val.val,hH b.val.property⟩,(mem_selectedRoots B H _).mpr b.val.property⟩,by
    rw [RowRestriction.row_fiber_card]
    exact b.property⟩
  left_inv b:=by apply Subtype.ext;apply Subtype.ext;apply Subtype.ext;rfl
  right_inv b:=by apply Subtype.ext;apply Subtype.ext;rfl

 omit [Fintype R] in
 omit [Fintype X] in
 theorem padding_width_le (f : X→ R) (B H : Finset R) (hH : B⊆H)
    (h4 : ∀r,Nat.card {x : X//f x=r}≤4) :
    DegreePadding.width (paddingDegree f B H h4)≤ noncubicCount f B:=
  (AnchoredNetwork.anchoredPadding_width_le_noncubic (RowRestriction.row f H)
    (selectedRoots B H) (root_fiber_card_le_four f B H h4)).trans_eq
      (Nat.card_congr (selectedNoncubicEquiv f B H hH))

 omit [Fintype R] in
 omit [Fintype X] in
 theorem padding_rows_le (f : X→ R) (B H : Finset R) (hH : B⊆H)
    (h4 : ∀r,Nat.card {x : X//f x=r}≤4) :
    Nat.card (DegreePadding.Row (paddingDegree f B H h4))≤ B.card+noncubicCount f B:=by
  have h:=AnchoredNetwork.anchoredPadding_rows_le_noncubic (RowRestriction.row f H)
    (selectedRoots B H) (root_fiber_card_le_four f B H h4)
  rw [Nat.card_congr (selectedNoncubicEquiv f B H hH),selectedRoots_card B H hH] at h
  simpa only [paddingDegree,noncubicCount] using h

 omit [Fintype R] in
 theorem selected_slots_card_le (f : X→ R) (B H : Finset R) (hH : B⊆H)
    (h2 : ∀r,r∉B→ Nat.card {x : X//f x=r}=2)
    (h4 : ∀r,Nat.card {x : X//f x=r}≤4) (M : ℕ) (hM : H.card=B.card+M) :
    Nat.card (RowRestriction.Slots f H)≤4*B.card+2*M:=by
  have hs : (∑r : H,Nat.card {x : RowRestriction.Slots f H//RowRestriction.row f H x=r})=
      Nat.card (RowRestriction.Slots f H):=by
    simpa only [Nat.card_sigma] using Nat.card_congr (Equiv.sigmaFiberEquiv (RowRestriction.row f H))
  have hb : (∑r : H,if r∈selectedRoots B H then (1 : ℕ) else 0)=(selectedRoots B H).card:=by
    have he : Finset.univ.filter (fun r : H=>r∈selectedRoots B H)=selectedRoots B H:=by
      ext r
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    simpa only [Nat.cast_id,he] using Finset.sum_boole (R:=ℕ)
      (fun r : H=>r∈selectedRoots B H) Finset.univ
  calc
    _=∑r : H,Nat.card {x : RowRestriction.Slots f H//RowRestriction.row f H x=r}:=hs.symm
    _≤∑r : H,(2+2*(if r∈selectedRoots B H then 1 else 0)):=by
      apply Finset.sum_le_sum
      intro r hr
      rw [RowRestriction.row_fiber_card]
      by_cases hb : r.val∈B
      · rw [ite_eq_left ((mem_selectedRoots B H r).mpr hb)]
        exact h4 r.val
      · rw [ite_eq_right (fun h=>(hb ((mem_selectedRoots B H r).mp h))),h2 r.val hb]
    _=4*B.card+2*M:=by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,hb]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe]
      rw [selectedRoots_card B H hH,hM]
      simp only [Nat.cast_id]
      omega

noncomputable def alphabet (f : X→ R) (B : Finset R) (M c : ℕ) : ℕ:=
  let K:=B.card
  let e:=noncubicCount f B
  ((e+1)*(512^(K+e)*(K+e)^(3*(K+e)/2-2*(c-e))))*(4*K+2*M)^M*2^(4*K+2*M)

 omit [Fintype R] in
 theorem family_bits_card_le (f : X→ R) (B H : Finset R) (hH : B⊆H)
    (h2 : ∀r,r∉B→ Nat.card {x : X//f x=r}=2)
    (h4 : ∀r,Nat.card {x : X//f x=r}≤4) (hB : 0< B.card)
    (M c : ℕ) (hM : H.card=B.card+M) :
    Nat.card (Family f B H c ×(RowRestriction.Slots f H→ Fin 2))≤ alphabet f B M c:=by
  let d:=paddingDegree f B H h4
  let e:=noncubicCount f B
  let K:=B.card
  let V:=Nat.card (DegreePadding.Row d)
  have hw : DegreePadding.width d≤ e:=padding_width_le f B H hH h4
  have hv : V≤ K+e:=padding_rows_le f B H hH h4
  have hp : 0< K+e:=by dsimp only [K];omega
  have he : 3*V/2-2*(c-DegreePadding.width d)≤3*(K+e)/2-2*(c-e):=by omega
  have hc:=family_card_le f B H hH h2 h4 hB M c hM
  have hslots:=selected_slots_card_le f B H hH h2 h4 M hM
  have hfactor : (DegreePadding.width d+1)*(512^V*V^(3*V/2-2*(c-DegreePadding.width d)))≤
      (e+1)*(512^(K+e)*(K+e)^(3*(K+e)/2-2*(c-e))):=by
    apply Nat.mul_le_mul (by omega)
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hv)
    exact (Nat.pow_le_pow_left hv _).trans (Nat.pow_le_pow_right hp he)
  have hfamily : Nat.card (Family f B H c)≤
      ((e+1)*(512^(K+e)*(K+e)^(3*(K+e)/2-2*(c-e))))*(4*K+2*M)^M:=
    hc.trans (Nat.mul_le_mul hfactor (Nat.pow_le_pow_left hslots _))
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin]
  exact Nat.mul_le_mul hfamily (Nat.pow_le_pow_right (by omega) hslots)

abbrev UnionFamily (f : X→ R) (B : Finset R) (M c : ℕ):=
  ΣH : AnchoredNetwork.AnchoredRowSubset B M,Family f B H.val c ×(RowRestriction.Slots f H.val→ Fin 2)

 theorem union_family_card_mul_factorial_le (f : X→ R) (B : Finset R)
    (h2 : ∀r,r∉B→ Nat.card {x : X//f x=r}=2)
    (h4 : ∀r,Nat.card {x : X//f x=r}≤4) (hB : 0< B.card) (M c : ℕ) :
    Nat.card (UnionFamily f B M c)*M.factorial≤(Fintype.card R-B.card)^M*alphabet f B M c:=by
  have hc : Nat.card (UnionFamily f B M c)≤
      Nat.card (AnchoredNetwork.AnchoredRowSubset B M)*alphabet f B M c:=by
    rw [Nat.card_sigma]
    calc
      _≤∑H : AnchoredNetwork.AnchoredRowSubset B M,alphabet f B M c:=by
        apply Finset.sum_le_sum
        intro H hH
        exact family_bits_card_le f B H.val H.property.1 h2 h4 hB M c H.property.2
      _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]
  have hH:=AnchoredNetwork.anchoredRowSubset_card_mul_factorial_le B M
  calc
    _≤(Nat.card (AnchoredNetwork.AnchoredRowSubset B M)*alphabet f B M c)*M.factorial:=
      Nat.mul_le_mul_right _ hc
    _=(Nat.card (AnchoredNetwork.AnchoredRowSubset B M)*M.factorial)*alphabet f B M c:=by ac_rfl
    _≤ _:=Nat.mul_le_mul_right _ hH

 omit [Fintype R] in
 theorem family_components_le (f : X→ R) (B H : Finset R) (hH : B⊆H)
    (h2 : ∀r,r∉B→ Nat.card {x : X//f x=r}=2)
    (h4 : ∀r,Nat.card {x : X//f x=r}≤4) (c : ℕ) (C : Family f B H c) :
    2*c≤ B.card+3*noncubicCount f B:=by
  let d:=paddingDegree f B H h4
  let N : DegreePadding.Family d c :=(AnchoredNetwork.anchoredDegreeCode (RowRestriction.row f H) (selectedRoots B H)
    (interior_fiber_card_two f B H h2) (root_fiber_card_le_four f B H h4) c C).1
  have hc : Nat.card (Quotient (imageSetoid N.val Sigma.fst))=c:=N.property
  have hl:=DegreePadding.component_loss_le d N.val
  rw [hc] at hl
  have hp:=CubicExploration.two_mul_components_le_rows (DegreePadding.matching d N.val)
  simp only [←Nat.card_eq_fintype_card] at hp
  have hw:=padding_width_le f B H hH h4
  have hr:=padding_rows_le f B H hH h4
  change DegreePadding.width d≤ noncubicCount f B at hw
  change Nat.card (DegreePadding.Row d)≤ B.card+noncubicCount f B at hr
  change c≤ Nat.card (Quotient (imageSetoid (DegreePadding.matching d N.val) Prod.fst))+DegreePadding.width d at hl
  omega

end EllipsoidFitting.Graph.MatchingEdges.AnchoredSubset

end
