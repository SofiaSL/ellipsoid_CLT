import graph.cubic.matching_degree_padding_auxiliary
import graph.exact_horizontal_chain_labels
import graph.finite.quotient.boundary_merge
import graph.cubic.matching_physical_degree_padding

/-!
# Port anchored

This module collects the following parts, each in its own section:

- `port_anchored_cubic_count`: Joint terminal-component and pruning-partner alphabet
- `port_anchored_continuation_count`: Joint root seed count at the true anchored continuation cost
- `port_anchored_root_kernel`: Two-port suppression retains empty original root labels
- `port_anchored_degree_count`: Joint terminal/pruning count for actual root degrees zero through four
-/

/-! ## `port_anchored_cubic_count` -/

section

/-! # Joint terminal-component and pruning-partner alphabet

The terminal matching is computed by literal two-port suppression. Its
root-row relation equals the restriction of the ORIGINAL row relation.
The cubic component bound and the successive partner record jointly count
the original angle matching; the terminal alphabet is not counted twice.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AnchoredNetwork
open MatchingFiber FiniteIncidence InitialRootedWick.RootSkeleton CubicExploration
variable {X R : Type} [Fintype X] [Fintype R]

noncomputable def rootRow (f : X→ R) (B : Finset R) (x : RootPort f B) : B:=⟨f x.val,x.property⟩

private noncomputable def rootClassLabel (f : X→ R) (B : Finset R)
    (N : Wick.Pairing (id : RootPort f B→ RootPort f B)) (r : R) :
    Option (Quotient (imageSetoid N (rootRow f B))):=
  if hr : r∈B then some (Quotient.mk _ ⟨r,hr⟩) else none

omit [Fintype X] [Fintype R] in
private theorem rootClassLabel_root (f : X→ R) (B : Finset R)
    (N : Wick.Pairing (id : RootPort f B→ RootPort f B)) (b : B) :
    rootClassLabel f B N b.val=some (Quotient.mk _ b):=dite_eq_left b.property

 omit [Fintype X] [Fintype R] in
 theorem root_imageSetoid_comap (f : X→ R) (B : Finset R)
    (N : Wick.Pairing (id : RootPort f B→ RootPort f B)) :
    imageSetoid N (rootRow f B)=
      Setoid.comap (Subtype.val : B→ R) (imageSetoid N (fun x : RootPort f B=>f x.val)):=by
  have hlabel : imageSetoid N (fun x : RootPort f B=>f x.val)≤ Setoid.ker (rootClassLabel f B N):=by
    apply Setoid.eqvGen_le
    intro a b hg
    cases hg with
    | edge x=>
      change rootClassLabel f B N (rootRow f B (N.val x)).val=rootClassLabel f B N (rootRow f B x).val
      rw [rootClassLabel_root,rootClassLabel_root]
      exact congrArg some (Quotient.sound (Relation.EqvGen.rel _ _ (EdgeStep.edge x)))
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b hg
    cases hg with
    | edge x=>exact Relation.EqvGen.rel _ _ (EdgeStep.edge x)
  · intro a b hg
    have he:=hlabel hg
    change rootClassLabel f B N a.val=rootClassLabel f B N b.val at he
    rw [rootClassLabel_root,rootClassLabel_root] at he
    exact Quotient.exact (Option.some.inj he)

 omit [Fintype X] [Fintype R] in
 theorem rootRow_surjective (f : X→ R) (B : Finset R)
    (h3 : ∀r∈B,Nat.card {x : X//f x=r}=3) : Function.Surjective (rootRow f B):=by
  intro b
  have hp : 0< Nat.card {x : X//f x=b.val}:=by rw [h3 b.val b.property];decide
  obtain ⟨x⟩:=(Nat.card_pos_iff.mp hp).1
  refine ⟨⟨x.val,?_⟩,Subtype.ext x.property⟩
  exact x.property.symm ▸ b.property

 omit [Fintype X] [Fintype R] in
 theorem rootRow_fiber_card (f : X→ R) (B : Finset R)
    (h3 : ∀r∈B,Nat.card {x : X//f x=r}=3) (b : B) :
    Nat.card {x : RootPort f B//rootRow f B x=b}=3:=by
  let E : {x : RootPort f B//rootRow f B x=b}≃{x : X//f x=b.val}:=
    {toFun:=fun x=>⟨x.val.val,congrArg Subtype.val x.property⟩
     invFun:=fun x=>⟨⟨x.val,x.property.symm ▸ b.property⟩,Subtype.ext x.property⟩
     left_inv:=by intro x;apply Subtype.ext;apply Subtype.ext;rfl
     right_inv:=by intro x;apply Subtype.ext;rfl}
  rw [Nat.card_congr E,h3 b.val b.property]

private noncomputable def missingLabel (f : X→ R) (r : R) : Option R:=
  if r∈Set.range f then none else some r

omit [Fintype R] in
private theorem missingLabel_row (f : X→ R) (x : X) : missingLabel f (f x)=none:=
  ite_eq_left ⟨x,rfl⟩

 omit [Fintype R] in
 theorem imageSetoid_missing_isolated (f : X→ R) (P : Wick.Pairing (id : X→ X))
    {a b : R} (ha : a∉Set.range f) (hab : (imageSetoid P f).r a b) : a=b:=by
  have hlabel : imageSetoid P f≤ Setoid.ker (missingLabel f):=by
    apply Setoid.eqvGen_le
    intro a b h
    cases h with
    | edge x=>
      change missingLabel f (f (P.val x))=missingLabel f (f x)
      rw [missingLabel_row,missingLabel_row]
  have he : missingLabel f a=missingLabel f b:=hlabel hab
  rw [missingLabel,ite_eq_right ha] at he
  by_cases hb : b∈Set.range f
  · rw [missingLabel,ite_eq_left hb] at he
    cases he
  · rw [missingLabel,ite_eq_right hb] at he
    exact Option.some.inj he

 theorem terminal_root_setoid_general (f : X→ R) (B : Finset R)
    (h2 : ∀r,r∉B→ Nat.card {x : X//f x=r}=2) (P : Wick.Pairing (id : X→ X)) :
    imageSetoid (terminal f B h2 P) (rootRow f B)=
      Setoid.comap (Subtype.val : B→ R) (imageSetoid P f):=by
  rw [root_imageSetoid_comap]
  apply Setoid.ext
  intro a b
  change (imageSetoid (terminal f B h2 P) (fun x : RootPort f B=>f x.val)).r a.val b.val ↔
    (imageSetoid P f).r a.val b.val
  constructor
  · apply (show imageSetoid (terminal f B h2 P) (fun x : RootPort f B=>f x.val)≤ imageSetoid P f from ?_)
    apply Setoid.eqvGen_le
    intro u v h
    cases h with
    | edge x=>exact terminal_preserves_original_class f B h2 P x
  · intro hab
    by_cases ha : a.val∈Set.range f
    · by_cases hb : b.val∈Set.range f
      · obtain ⟨x,hx⟩:=ha
        obtain ⟨y,hy⟩:=hb
        let xr : RootPort f B:=⟨x,hx.symm ▸ a.property⟩
        let yr : RootPort f B:=⟨y,hy.symm ▸ b.property⟩
        have he:= (root_component_iff f B h2 P xr yr).mpr
          (show (imageSetoid P f).r (f xr.val) (f yr.val) from hx.symm ▸ hy.symm ▸ hab)
        exact hx ▸ hy ▸ he
      · have he : b.val=a.val:=imageSetoid_missing_isolated f P hb ((imageSetoid P f).symm hab)
        have he' : a=b:=Subtype.ext he.symm
        cases he'
        exact (imageSetoid (terminal f B h2 P) (fun x : RootPort f B=>f x.val)).refl a.val
    · have he : a.val=b.val:=imageSetoid_missing_isolated f P ha hab
      have he' : a=b:=Subtype.ext he
      cases he'
      exact (imageSetoid (terminal f B h2 P) (fun x : RootPort f B=>f x.val)).refl a.val

abbrev AnchoredCubicFamily (f : X→ R) (B : Finset R) (c : ℕ):=
  {P : Wick.Pairing (id : X→ X)//
    Nat.card (Quotient (Setoid.comap (Subtype.val : B→ R) (imageSetoid P f)))=c}

noncomputable def anchoredCubicCode (f : X→ R) (B : Finset R)
    (h2 : ∀r,r∉B→ Nat.card {x : X//f x=r}=2)
    (h3 : ∀r∈B,Nat.card {x : X//f x=r}=3) (c : ℕ) (P : AnchoredCubicFamily f B c) :
    CubicFamily B c×PruningPartners (RootPort f B) (Fintype.card (InteriorRow B)):=
  (physicalCubicFamilyCode (rootRow f B) (rootRow_fiber_card f B h3) c
    ⟨terminal f B h2 P.val,by rw [terminal_root_setoid_general f B h2 P.val];exact P.property⟩,
    partners f B h2 P.val)

 theorem anchoredCubicCode_injective (f : X→ R) (B : Finset R)
    (h2 : ∀r,r∉B→ Nat.card {x : X//f x=r}=2)
    (h3 : ∀r∈B,Nat.card {x : X//f x=r}=3) (c : ℕ) :
    Function.Injective (anchoredCubicCode f B h2 h3 c):=by
  intro P G he
  have hfirst:=congrArg Prod.fst he
  have hterm := physicalCubicFamilyCode_injective (rootRow f B) (rootRow_fiber_card f B h3) c hfirst
  have ht : terminal f B h2 P.val=terminal f B h2 G.val:=congrArg Subtype.val hterm
  have hp : partners f B h2 P.val=partners f B h2 G.val:=congrArg Prod.snd he
  exact Subtype.ext (terminal_partners_injective f B h2 (Prod.ext ht hp))

 theorem anchoredCubicFamily_card_le (f : X→ R) (B : Finset R)
    (h2 : ∀r,r∉B→ Nat.card {x : X//f x=r}=2)
    (h3 : ∀r∈B,Nat.card {x : X//f x=r}=3) (c : ℕ) :
    Nat.card (AnchoredCubicFamily f B c)≤
      (512^B.card*B.card^(3*B.card/2-2*c))*Nat.card X^(Fintype.card (InteriorRow B)):=by
  have hi:=Nat.card_le_card_of_injective (anchoredCubicCode f B h2 h3 c) (anchoredCubicCode_injective f B h2 h3 c)
  have hN : Nat.card (IteratedSlots (RootPort f B) (Fintype.card (InteriorRow B)))≤ Nat.card X:=
    (Nat.card_congr (coordinates f B h2)).symm.le
  have hp:=pruningPartners_card_le_cap (RootPort f B) (Fintype.card (InteriorRow B)) (Nat.card X) hN
  have hc:=cubicFamily_card_le (R:=B) c
  simp only [Fintype.card_coe] at hc
  exact hi.trans (by rw [Nat.card_prod];exact Nat.mul_le_mul hc hp)

end EllipsoidFitting.Graph.MatchingEdges.AnchoredNetwork

end

/-! ## `port_anchored_continuation_count` -/

section

/-! # Joint root seed count at the true anchored continuation cost

Every row in this restricted domain belongs to an actual class meeting
an original root. The exact class ledger determines the terminal component
count from κ and M. Hence there is no extra component-count choice, and the
terminal power remains K/2+κ-M before pruning partners restore M.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AnchoredNetwork
open MatchingFiber QuotientAnchorLedger
variable {X R : Type} [Fintype X] [Fintype R]

omit [Fintype X] in
abbrev AnchoredContinuationFamily (f : X→ R) (B : Finset R) (κ : ℕ):=
  {P : Wick.Pairing (id : X→ X)//
    (∀r,∃b∈B,(imageSetoid P f).r r b) ∧
    (∀C∈anchorClasses (imageSetoid P f) B,2≤(quotientPhysicalSupport (imageSetoid P f) C).card) ∧
    anchoredContinuationCost (imageSetoid P f) B=κ}

 omit [Fintype X] in
 theorem anchoredContinuationFamily_class_identity (f : X→ R) (B : Finset R) (κ : ℕ)
    (P : AnchoredContinuationFamily f B κ) :
    κ+2*Nat.card (Quotient (Setoid.comap (Subtype.val : B→ R) (imageSetoid P.val f)))=
      B.card+Fintype.card (InteriorRow B):=by
  have hH : anchoredSupport (imageSetoid P.val f) B=Finset.univ:=by
    apply Finset.eq_univ_of_forall
    intro r
    exact (mem_anchoredSupport_iff _ B r).mpr (P.property.1 r)
  have hM : addedRows (imageSetoid P.val f) B=Fintype.card (InteriorRow B):=by
    unfold addedRows
    rw [hH,Finset.card_univ]
    change Fintype.card R-B.card=Fintype.card {r : R//¬r∈B}
    rw [Fintype.card_subtype_compl,Fintype.card_coe]
  have hc:=anchoredContinuationCost_identity (imageSetoid P.val f) B P.property.2.1
  rw [P.property.2.2,hM] at hc
  rw [rootClassQuotient_card]
  exact hc

noncomputable def anchoredContinuationCode (f : X→ R) (B : Finset R) (κ : ℕ)
    (P : AnchoredContinuationFamily f B κ) :
    AnchoredCubicFamily f B ((B.card+Fintype.card (InteriorRow B)-κ)/2):=by
  refine ⟨P.val,?_⟩
  have h:=anchoredContinuationFamily_class_identity f B κ P
  omega

 omit [Fintype X] in
 theorem anchoredContinuationCode_injective (f : X→ R) (B : Finset R) (κ : ℕ) :
    Function.Injective (anchoredContinuationCode f B κ):=by
  intro P G he
  have hv:=congrArg (fun Z : AnchoredCubicFamily f B ((B.card+Fintype.card (InteriorRow B)-κ)/2)=>Z.val) he
  exact Subtype.ext hv

/-- Exact terminal exponent, with all actual added-row addresses still unordered. -/
 theorem anchoredContinuationFamily_card_le (f : X→ R) (B : Finset R)
    (h2 : ∀r,r∉B→ Nat.card {x : X//f x=r}=2)
    (h3 : ∀r∈B,Nat.card {x : X//f x=r}=3) (κ : ℕ) :
    Nat.card (AnchoredContinuationFamily f B κ)≤
      (512^B.card*B.card^(B.card/2+κ-Fintype.card (InteriorRow B)))*
        Nat.card X^(Fintype.card (InteriorRow B)):=by
  by_cases hn : Nonempty (AnchoredContinuationFamily f B κ)
  · obtain ⟨P⟩:=hn
    have h:=anchoredContinuationFamily_class_identity f B κ P
    let c:=(B.card+Fintype.card (InteriorRow B)-κ)/2
    have hc : κ+2*c=B.card+Fintype.card (InteriorRow B):=by dsimp only [c];omega
    have he : 3*B.card/2-2*c=B.card/2+κ-Fintype.card (InteriorRow B):=by omega
    have hi:=Nat.card_le_card_of_injective (anchoredContinuationCode f B κ)
      (anchoredContinuationCode_injective f B κ)
    have hb:=anchoredCubicFamily_card_le f B h2 h3 c
    rw [he] at hb
    exact hi.trans hb
  · let : IsEmpty (AnchoredContinuationFamily f B κ):=⟨fun P=>hn ⟨P⟩⟩
    simp

end EllipsoidFitting.Graph.MatchingEdges.AnchoredNetwork

end

/-! ## `port_anchored_root_kernel` -/

section

/-! # Two-port suppression retains empty original root labels

The terminal matching has ports only at occupied roots, but its image
setoid is carried by ALL original root labels. Empty root labels remain
isolated. The terminal root kernel therefore equals the exact original
root kernel without any nonempty or cubic root-fiber hypothesis.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AnchoredNetwork
open MatchingFiber FiniteIncidence InitialRootedWick.RootSkeleton
variable {X R : Type} [Fintype X] [Fintype R]

omit [Fintype X] [Fintype R] in
noncomputable def rootRowFiberEquiv (f : X→ R) (B : Finset R) (b : B) :
    {x : RootPort f B//rootRow f B x=b}≃{x : X//f x=b.val} where
  toFun x:=⟨x.val.val,congrArg Subtype.val x.property⟩
  invFun x:=⟨⟨x.val,x.property.symm ▸ b.property⟩,Subtype.ext x.property⟩
  left_inv x:=by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv x:=by apply Subtype.ext;rfl

 omit [Fintype X] [Fintype R] in
 theorem rootRow_fiber_card_eq (f : X→ R) (B : Finset R) (b : B) :
    Nat.card {x : RootPort f B//rootRow f B x=b}=Nat.card {x : X//f x=b.val}:=
  Nat.card_congr (rootRowFiberEquiv f B b)

end EllipsoidFitting.Graph.MatchingEdges.AnchoredNetwork

end

/-! ## `port_anchored_degree_count` -/

section

/-! # Joint terminal/pruning count for actual root degrees zero through four

Two-port interior suppression retains every literal root label, including
empty fibers. The computed terminal matching is recharted on its actual
root fibers, then deterministically padded. Its exact component loss is
confined to the noncubic width. The successive original pruning partners
are recorded only once.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AnchoredNetwork
open MatchingFiber FiniteIncidence InitialRootedWick.RootSkeleton
variable {X R : Type} [Fintype X] [Fintype R]

 omit [Fintype X] [Fintype R] in
 theorem rootRow_fiber_card_le_four (f : X→ R) (B : Finset R)
    (h4 : ∀r∈B,Nat.card {x : X//f x=r}≤4) (b : B) :
    Nat.card {x : RootPort f B//rootRow f B x=b}≤4:=by
  rw [rootRow_fiber_card_eq]
  exact h4 b.val b.property

noncomputable def anchoredDegreeCode (f : X→ R) (B : Finset R)
    (h2 : ∀r,r∉B→ Nat.card {x : X//f x=r}=2)
    (h4 : ∀r∈B,Nat.card {x : X//f x=r}≤4) (c : ℕ) (P : AnchoredCubicFamily f B c) :
    DegreePadding.Family (DegreePadding.physicalDegree (rootRow f B)
      (rootRow_fiber_card_le_four f B h4)) c ×
      PruningPartners (RootPort f B) (Fintype.card (InteriorRow B)):=
  (DegreePadding.physicalFamilyCode (rootRow f B) (rootRow_fiber_card_le_four f B h4) c
    ⟨terminal f B h2 P.val,by rw [terminal_root_setoid_general f B h2 P.val];exact P.property⟩,
    partners f B h2 P.val)

 theorem anchoredDegreeCode_injective (f : X→ R) (B : Finset R)
    (h2 : ∀r,r∉B→ Nat.card {x : X//f x=r}=2)
    (h4 : ∀r∈B,Nat.card {x : X//f x=r}≤4) (c : ℕ) :
    Function.Injective (anchoredDegreeCode f B h2 h4 c):=by
  intro P U he
  have hfirst:=congrArg Prod.fst he
  have hterm:=DegreePadding.physicalFamilyCode_injective (rootRow f B)
    (rootRow_fiber_card_le_four f B h4) c hfirst
  have ht : terminal f B h2 P.val=terminal f B h2 U.val:=congrArg Subtype.val hterm
  have hp : partners f B h2 P.val=partners f B h2 U.val:=congrArg Prod.snd he
  exact Subtype.ext (terminal_partners_injective f B h2 (Prod.ext ht hp))

noncomputable def anchoredPaddingDegree (f : X→ R) (B : Finset R)
    (h4 : ∀r∈B,Nat.card {x : X//f x=r}≤4) : B→ Fin 5:=
  DegreePadding.physicalDegree (rootRow f B) (rootRow_fiber_card_le_four f B h4)

 theorem anchoredDegreeFamily_card_le (f : X→ R) (B : Finset R)
    (h2 : ∀r,r∉B→ Nat.card {x : X//f x=r}=2)
    (h4 : ∀r∈B,Nat.card {x : X//f x=r}≤4) (c : ℕ) (hB : 0< B.card) :
    let d:=anchoredPaddingDegree f B h4
    Nat.card (AnchoredCubicFamily f B c)≤
      ((DegreePadding.width d+1)*
        (512^(Fintype.card (DegreePadding.Row d))*(Fintype.card (DegreePadding.Row d))^
          (3*Fintype.card (DegreePadding.Row d)/2-2*(c-DegreePadding.width d))))*
      Nat.card X^(Fintype.card (InteriorRow B)):=by
  dsimp only
  have hi:=Nat.card_le_card_of_injective (anchoredDegreeCode f B h2 h4 c)
    (anchoredDegreeCode_injective f B h2 h4 c)
  have hN : Nat.card (IteratedSlots (RootPort f B) (Fintype.card (InteriorRow B)))≤ Nat.card X:=
    (Nat.card_congr (coordinates f B h2)).symm.le
  have hp:=pruningPartners_card_le_cap (RootPort f B) (Fintype.card (InteriorRow B)) (Nat.card X) hN
  have hn : Nonempty B:=Fintype.card_pos_iff.mp (by simpa only [Fintype.card_coe] using hB)
  obtain ⟨b⟩:=hn
  have hpos : 0< Fintype.card (DegreePadding.Row (anchoredPaddingDegree f B h4)):=
    Fintype.card_pos_iff.mpr ⟨Sum.inl b⟩
  have hc:=DegreePadding.family_card_le (anchoredPaddingDegree f B h4) c hpos
  exact hi.trans (by rw [Nat.card_prod];exact Nat.mul_le_mul hc hp)

noncomputable def rootNoncubicEquiv (f : X→ R) (B : Finset R) :
    {b : B//Nat.card {x : RootPort f B//rootRow f B x=b}≠3}≃
      {b : B//Nat.card {x : X//f x=b.val}≠3} where
  toFun b:=⟨b.val,by simpa only [rootRow_fiber_card_eq] using b.property⟩
  invFun b:=⟨b.val,by simpa only [rootRow_fiber_card_eq] using b.property⟩
  left_inv b:=by apply Subtype.ext;rfl
  right_inv b:=by apply Subtype.ext;rfl

 omit [Fintype X] [Fintype R] in
 theorem anchoredPadding_width_le_noncubic (f : X→ R) (B : Finset R)
    (h4 : ∀r∈B,Nat.card {x : X//f x=r}≤4) :
    DegreePadding.width (anchoredPaddingDegree f B h4)≤
      Nat.card {b : B//Nat.card {x : X//f x=b.val}≠3}:=
  (DegreePadding.physical_width_le_noncubic (rootRow f B) (rootRow_fiber_card_le_four f B h4)).trans_eq
    (Nat.card_congr (rootNoncubicEquiv f B))

 omit [Fintype X] [Fintype R] in
 theorem anchoredPadding_rows_le_noncubic (f : X→ R) (B : Finset R)
    (h4 : ∀r∈B,Nat.card {x : X//f x=r}≤4) :
    Nat.card (DegreePadding.Row (anchoredPaddingDegree f B h4))≤ B.card+
      Nat.card {b : B//Nat.card {x : X//f x=b.val}≠3}:=by
  have h:=DegreePadding.physical_row_card_le_noncubic (rootRow f B) (rootRow_fiber_card_le_four f B h4)
  rw [Nat.card_congr (rootNoncubicEquiv f B),Fintype.card_coe] at h
  exact h

end EllipsoidFitting.Graph.MatchingEdges.AnchoredNetwork

end
