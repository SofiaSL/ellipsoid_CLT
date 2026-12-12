import graph.cubic.matching_degree_padding_auxiliary
import graph.matching.root_internal_edge_join

/-!
# Matching physical degree padding

This module collects the following parts, each in its own section:

- `matching_degree_padding_matching`: Deterministic cubic matching with exact original-port replay
- `matching_degree_padding_components`: Exact quotient of the literal degree-padded matching
- `matching_degree_padding_count`: Component-sensitive count after genuine degree padding
- `matching_physical_degree_padding`: Cubic padding on computed original physical fibers
-/

/-! ## `matching_degree_padding_matching` -/

section

/-! # Deterministic cubic matching with exact original-port replay

The complement of the literal original-port embedding is exactly the
fixed auxiliary domain. Gluing the original matching to those fixed
mates gives a true cubic matching. Every original mate is retained
verbatim under the embedding; auxiliary choices contribute no alphabet.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.DegreePadding
open InitialRootedWick.RootSkeleton
variable {R : Type} [Fintype R]

noncomputable def auxiliaryAddress (d : R→ Fin 5) (p : Port d) : Option (Auxiliary d):=by
  rcases p with ⟨s,u⟩
  cases s with
  | inl r=>
    by_cases h0 : d r=0
    · exact some (Sum.inl (⟨r,h0⟩,u,0))
    · by_cases h1 : d r=1
      · exact if u=0 then none else some (Sum.inr (Sum.inl (⟨r,h1⟩,if u=1 then 0 else 1)))
      · by_cases h2 : d r=2
        · exact if u=2 then some (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl ⟨r,h2⟩))))) else none
        · by_cases h3 : d r=3
          · exact none
          · have h4 : d r=4:=by
              apply Fin.ext
              have hh:=(d r).isLt
              have hh0 : (d r).val≠0:=fun h=> h0 (Fin.ext h)
              have hh1 : (d r).val≠1:=fun h=> h1 (Fin.ext h)
              have hh2 : (d r).val≠2:=fun h=> h2 (Fin.ext h)
              have hh3 : (d r).val≠3:=fun h=> h3 (Fin.ext h)
              omega
            exact if u=2 then some (Sum.inr (Sum.inr (Sum.inl (⟨r,h4⟩,0)))) else none
  | inr s=>
    cases s with
    | inl r=>
      by_cases h0 : d r.val=0
      · exact some (Sum.inl (⟨r.val,h0⟩,u,1))
      · have h4 : d r.val=4:=r.property.resolve_left h0
        exact if u=2 then some (Sum.inr (Sum.inr (Sum.inl (⟨r.val,h4⟩,1)))) else none
    | inr r=>
      exact if u=0 then some (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr r)))))
        else some (Sum.inr (Sum.inr (Sum.inr (Sum.inr (r,if u=1 then 0 else 1)))))

 theorem auxiliaryAddress_auxiliary (d : R→ Fin 5) (x : Auxiliary d) :
    auxiliaryAddress d (auxiliary d x)=some x:=by
  rcases x with a|a
  · rcases a with ⟨r,u,v⟩
    fin_cases v <;> simp [auxiliaryAddress,auxiliary,r.property]
  · rcases a with a|a
    · rcases a with ⟨r,v⟩
      fin_cases v <;> simp [auxiliaryAddress,auxiliary,r.property]
    · rcases a with a|a
      · rcases a with ⟨r,v⟩
        fin_cases v <;> simp [auxiliaryAddress,auxiliary,r.property]
      · rcases a with a|a
        · cases a with
          | inl r=> simp [auxiliaryAddress,auxiliary,deficiencyPort,r.property]
          | inr r=> simp [auxiliaryAddress,auxiliary,deficiencyPort]
        · rcases a with ⟨r,v⟩
          fin_cases v <;> simp [auxiliaryAddress,auxiliary]

 theorem auxiliaryAddress_sound (d : R→ Fin 5) (p : Port d) :
    (auxiliaryAddress d p).map (auxiliary d)=if p∈Set.range (original d) then none else some p:=by
  rcases p with ⟨s,u⟩
  cases s with
  | inl r=>
    simp only [original_range_old]
    generalize hd : d r=v
    fin_cases v <;> fin_cases u <;>
      simp [auxiliaryAddress,auxiliary,deficiencyPort,hd]
  | inr s=>
    cases s with
    | inl r=>
      simp only [original_range_split]
      rcases r with ⟨r,hr⟩
      rcases hr with h0|h4
      · fin_cases u <;> simp [auxiliaryAddress,auxiliary,h0]
      · fin_cases u <;> simp [auxiliaryAddress,auxiliary,h4]
    | inr r=>
      rw [ite_eq_right (original_not_range_dummy d r u)]
      fin_cases u <;> simp [auxiliaryAddress,auxiliary,deficiencyPort]

 theorem auxiliary_injective (d : R→ Fin 5) : Function.Injective (auxiliary d):=by
  intro a b he
  have h:=congrArg (auxiliaryAddress d) he
  rw [auxiliaryAddress_auxiliary,auxiliaryAddress_auxiliary] at h
  exact Option.some.inj h

noncomputable def auxiliaryEquiv (d : R→ Fin 5) :
    Auxiliary d≃{p : Port d//p∉Set.range (original d)}:=
  Equiv.ofBijective (fun a=>⟨auxiliary d a,auxiliary_not_original d a⟩) (by
    constructor
    · intro a b he
      exact auxiliary_injective d (congrArg Subtype.val he)
    · intro p
      have hs:=auxiliaryAddress_sound d p.val
      rw [ite_eq_right p.property] at hs
      cases ha : auxiliaryAddress d p.val with
      | none=> rw [ha] at hs;cases hs
      | some a=>
        refine ⟨a,Subtype.ext ?_⟩
        rw [ha] at hs
        exact Option.some.inj hs)

noncomputable def slotEquiv (d : R→ Fin 5) : Original d⊕Auxiliary d≃ Port d:=
  (Equiv.sumCongr (Equiv.ofInjective (original d) (original_injective d)) (auxiliaryEquiv d)).trans
    (Equiv.sumCompl (fun p : Port d=> p∈Set.range (original d)))

 theorem slotEquiv_original (d : R→ Fin 5) (x : Original d) :
    slotEquiv d (Sum.inl x)=original d x:=rfl
 theorem slotEquiv_auxiliary (d : R→ Fin 5) (x : Auxiliary d) :
    slotEquiv d (Sum.inr x)=auxiliary d x:=rfl

noncomputable def sumMatching {A C : Type} (P : Wick.Pairing (id : A→ A))
    (Q : Wick.Pairing (id : C→ C)) : Wick.Pairing (id : A⊕C→ A⊕C):=by
  let F : A⊕C→ A⊕C:=Sum.map P.val Q.val
  have hi : Function.Involutive F:=by
    intro z
    cases z with
    | inl a=> exact congrArg Sum.inl (P.property.1 a)
    | inr c=> exact congrArg Sum.inr (Q.property.1 c)
  refine ⟨hi.toPerm F,hi,?_⟩
  intro z hz
  cases z with
  | inl a=> exact P.property.2 a (Sum.inl.inj hz)
  | inr c=> exact Q.property.2 c (Sum.inr.inj hz)

noncomputable def matching (d : R→ Fin 5) (P : Wick.Pairing (id : Original d→ Original d)) :
    Wick.Pairing (id : Port d→ Port d):=
  plainMatchingEquiv (slotEquiv d) (sumMatching P (auxiliaryMatching d))

 theorem matching_original (d : R→ Fin 5) (P : Wick.Pairing (id : Original d→ Original d))
    (x : Original d) : (matching d P).val (original d x)=original d (P.val x):=
  plainMatchingEquiv_apply (slotEquiv d) (sumMatching P (auxiliaryMatching d)) (Sum.inl x)

 theorem matching_auxiliary (d : R→ Fin 5) (P : Wick.Pairing (id : Original d→ Original d))
    (x : Auxiliary d) : (matching d P).val (auxiliary d x)=auxiliary d ((auxiliaryMatching d).val x):=
  plainMatchingEquiv_apply (slotEquiv d) (sumMatching P (auxiliaryMatching d)) (Sum.inr x)

 theorem matching_injective (d : R→ Fin 5) : Function.Injective (matching d):=by
  intro P U he
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply original_injective d
  exact (matching_original d P x).symm.trans
    ((congrArg (fun N=>(N.val (original d x))) he).trans (matching_original d U x))

end EllipsoidFitting.Graph.MatchingEdges.DegreePadding

end

/-! ## `matching_degree_padding_components` -/

section

/-! # Exact quotient of the literal degree-padded matching

Every projection fiber is joined by the fixed auxiliary edges. The
padded quotient is exactly the original row kernel joined with the
computed degree-two deficiency pairs. Therefore only those fixed pairs
can merge original components, and the genuine half-edge loss bounds
that change.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.DegreePadding
open MatchingFiber FiniteIncidence
variable {R : Type} [Fintype R]

private theorem dummy_mate_exists (d : R→ Fin 5) (u : OddRow d) :
    ∃r : TwoRow d,(deficiencyMatching d).val (Sum.inr u)=Sum.inl r:=by
  cases h : (deficiencyMatching d).val (Sum.inr u) with
  | inl r=> exact ⟨r,rfl⟩
  | inr v=>
    have hv : v=u:=Subsingleton.elim v u
    exact False.elim ((deficiencyMatching d).property.2 (Sum.inr u)
      (h.trans (congrArg Sum.inr hv)))

noncomputable def dummyAnchor (d : R→ Fin 5) (u : OddRow d) : TwoRow d:=
  Classical.choose (dummy_mate_exists d u)

 theorem deficiencyMatching_dummy (d : R→ Fin 5) (u : OddRow d) :
    (deficiencyMatching d).val (Sum.inr u)=Sum.inl (dummyAnchor d u):=
  Classical.choose_spec (dummy_mate_exists d u)

noncomputable def projection (d : R→ Fin 5) : Row d→ R
  | Sum.inl r=> r
  | Sum.inr (Sum.inl r)=> r.val
  | Sum.inr (Sum.inr u)=>(dummyAnchor d u).val

 theorem projection_original (d : R→ Fin 5) (x : Original d) :
    projection d (original d x).1=x.1:=by
  by_cases hd : d x.1=4
  · by_cases hx : x.2.val<2
    · simp only [original,dite_eq_left hd,dite_eq_left hx,projection]
    · simp only [original,dite_eq_left hd,dite_eq_right hx,projection]
  · simp only [original,dite_eq_right hd,projection]

noncomputable def auxiliaryLabel (d : R→ Fin 5) (a : Auxiliary d) : R:=projection d (auxiliary d a).1
noncomputable def deficiencyLabel (d : R→ Fin 5) : TwoRow d⊕OddRow d→ R
  | Sum.inl r=> r.val
  | Sum.inr u=>(dummyAnchor d u).val

noncomputable def deficiencyAux (d : R→ Fin 5) (z : TwoRow d⊕OddRow d) : Auxiliary d:=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl z)))

 theorem auxiliaryLabel_deficiency (d : R→ Fin 5) (z : TwoRow d⊕OddRow d) :
    auxiliaryLabel d (deficiencyAux d z)=deficiencyLabel d z:=by
  cases z <;> rfl

 theorem auxiliary_kernel_eq_deficiency (d : R→ Fin 5) :
    imageSetoid (auxiliaryMatching d) (auxiliaryLabel d)=
      imageSetoid (deficiencyMatching d) (deficiencyLabel d):=by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b hg
    cases hg with
    | edge z=>
      rcases z with z|z
      · rcases z with ⟨r,u,v⟩
        fin_cases v <;> change (imageSetoid (deficiencyMatching d) (deficiencyLabel d)).r r.val r.val <;>
          exact (imageSetoid _ _).refl _
      · rcases z with z|z
        · rcases z with ⟨r,v⟩
          fin_cases v <;> change (imageSetoid (deficiencyMatching d) (deficiencyLabel d)).r r.val r.val <;>
            exact (imageSetoid _ _).refl _
        · rcases z with z|z
          · rcases z with ⟨r,v⟩
            fin_cases v <;> change (imageSetoid (deficiencyMatching d) (deficiencyLabel d)).r r.val r.val <;>
              exact (imageSetoid _ _).refl _
          · rcases z with z|z
            · change (imageSetoid (deficiencyMatching d) (deficiencyLabel d)).r
                (auxiliaryLabel d (deficiencyAux d ((deficiencyMatching d).val z)))
                (auxiliaryLabel d (deficiencyAux d z))
              rw [auxiliaryLabel_deficiency,auxiliaryLabel_deficiency]
              exact Relation.EqvGen.rel _ _ (EdgeStep.edge z)
            · rcases z with ⟨u,v⟩
              fin_cases v <;> change (imageSetoid (deficiencyMatching d) (deficiencyLabel d)).r
                (dummyAnchor d u).val (dummyAnchor d u).val <;> exact (imageSetoid _ _).refl _
  · apply Setoid.eqvGen_le
    intro a b hg
    cases hg with
    | edge z=>
      have h : (imageSetoid (auxiliaryMatching d) (auxiliaryLabel d)).r
          (auxiliaryLabel d ((auxiliaryMatching d).val (deficiencyAux d z)))
          (auxiliaryLabel d (deficiencyAux d z)):=
        Relation.EqvGen.rel _ _ (EdgeStep.edge (deficiencyAux d z))
      change (imageSetoid (auxiliaryMatching d) (auxiliaryLabel d)).r
        (auxiliaryLabel d (deficiencyAux d ((deficiencyMatching d).val z)))
        (auxiliaryLabel d (deficiencyAux d z)) at h
      rw [auxiliaryLabel_deficiency,auxiliaryLabel_deficiency] at h
      exact h

 theorem auxiliary_edge (d : R→ Fin 5) (P : Wick.Pairing (id : Original d→ Original d))
    (a : Auxiliary d) : (imageSetoid (matching d P) Prod.fst).r
      (auxiliary d ((auxiliaryMatching d).val a)).1 (auxiliary d a).1:=by
  have h : (imageSetoid (matching d P) Prod.fst).r
      ((matching d P).val (auxiliary d a)).1 (auxiliary d a).1:=
    Relation.EqvGen.rel _ _ (EdgeStep.edge (auxiliary d a))
  rw [matching_auxiliary] at h
  exact h

 theorem projection_fiber_related (d : R→ Fin 5) (P : Wick.Pairing (id : Original d→ Original d))
    (r : Row d) : (imageSetoid (matching d P) Prod.fst).r (Sum.inl (projection d r)) r:=by
  cases r with
  | inl r=> exact (imageSetoid _ _).refl _
  | inr r=>
    cases r with
    | inl r=>
      rcases r with ⟨r,hr⟩
      rcases hr with h0|h4
      · have h:=auxiliary_edge d P (Sum.inl (⟨r,h0⟩,0,0))
        exact (imageSetoid (matching d P) Prod.fst).symm h
      · have h:=auxiliary_edge d P (Sum.inr (Sum.inr (Sum.inl (⟨r,h4⟩,0))))
        exact (imageSetoid (matching d P) Prod.fst).symm h
    | inr u=>
      have h:=auxiliary_edge d P (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr u)))))
      change (imageSetoid (matching d P) Prod.fst).r
        (deficiencyPort d ((deficiencyMatching d).val (Sum.inr u))).1 (Sum.inr (Sum.inr u)) at h
      rw [deficiencyMatching_dummy] at h
      exact h

 theorem padded_kernel_projects (d : R→ Fin 5) (P : Wick.Pairing (id : Original d→ Original d)) :
    imageSetoid (matching d P) Prod.fst≤ Setoid.comap (projection d)
      (imageSetoid P Sigma.fst⊔imageSetoid (auxiliaryMatching d) (auxiliaryLabel d)):=by
  apply Setoid.eqvGen_le
  intro a b hg
  cases hg with
  | edge z=>
    obtain ⟨u,rfl⟩:=(slotEquiv d).surjective z
    cases u with
    | inl x=>
      change (imageSetoid P Sigma.fst⊔imageSetoid (auxiliaryMatching d) (auxiliaryLabel d)).r
        (projection d ((matching d P).val (original d x)).1) (projection d (original d x).1)
      rw [matching_original,projection_original,projection_original]
      exact (le_sup_left : imageSetoid P Sigma.fst≤ _)
        (Relation.EqvGen.rel _ _ (EdgeStep.edge x))
    | inr x=>
      change (imageSetoid P Sigma.fst⊔imageSetoid (auxiliaryMatching d) (auxiliaryLabel d)).r
        (projection d ((matching d P).val (auxiliary d x)).1) (projection d (auxiliary d x).1)
      rw [matching_auxiliary]
      exact (le_sup_right : imageSetoid (auxiliaryMatching d) (auxiliaryLabel d)≤ _)
        (Relation.EqvGen.rel _ _ (EdgeStep.edge x))

 theorem original_aux_kernels_lift (d : R→ Fin 5) (P : Wick.Pairing (id : Original d→ Original d)) :
    imageSetoid P Sigma.fst⊔imageSetoid (auxiliaryMatching d) (auxiliaryLabel d)≤
      Setoid.comap (Sum.inl : R→ Row d) (imageSetoid (matching d P) Prod.fst):=by
  apply sup_le
  · apply Setoid.eqvGen_le
    intro a b hg
    cases hg with
    | edge x=>
      have hx : (imageSetoid (matching d P) Prod.fst).r (original d (P.val x)).1 (original d x).1:=by
        have h : (imageSetoid (matching d P) Prod.fst).r
            ((matching d P).val (original d x)).1 (original d x).1:=
          Relation.EqvGen.rel _ _ (EdgeStep.edge (original d x))
        rw [matching_original] at h
        exact h
      have ha:=projection_fiber_related d P (original d (P.val x)).1
      have hb:=projection_fiber_related d P (original d x).1
      rw [projection_original] at ha hb
      exact (imageSetoid (matching d P) Prod.fst).trans ha
        ((imageSetoid (matching d P) Prod.fst).trans hx ((imageSetoid (matching d P) Prod.fst).symm hb))
  · apply Setoid.eqvGen_le
    intro a b hg
    cases hg with
    | edge x=>
      have hx:=auxiliary_edge d P x
      have ha:=projection_fiber_related d P (auxiliary d ((auxiliaryMatching d).val x)).1
      have hb:=projection_fiber_related d P (auxiliary d x).1
      exact (imageSetoid (matching d P) Prod.fst).trans ha
        ((imageSetoid (matching d P) Prod.fst).trans hx ((imageSetoid (matching d P) Prod.fst).symm hb))

noncomputable def quotientEquiv (d : R→ Fin 5) (P : Wick.Pairing (id : Original d→ Original d)) :
    Quotient (imageSetoid (matching d P) Prod.fst)≃
      Quotient (imageSetoid P Sigma.fst⊔imageSetoid (auxiliaryMatching d) (auxiliaryLabel d)) where
  toFun:=Quotient.map (projection d) (fun _ _ h=> padded_kernel_projects d P h)
  invFun:=Quotient.map Sum.inl (fun _ _ h=> original_aux_kernels_lift d P h)
  left_inv:=by
    intro C
    induction C using Quotient.inductionOn with
    | h r=> exact Quotient.sound (projection_fiber_related d P r)
  right_inv:=by
    intro C
    induction C using Quotient.inductionOn with
    | h r=> rfl

 theorem component_card_identity (d : R→ Fin 5) (P : Wick.Pairing (id : Original d→ Original d)) :
    Nat.card (Quotient (imageSetoid (matching d P) Prod.fst))=
      Nat.card (Quotient (imageSetoid P Sigma.fst⊔imageSetoid (deficiencyMatching d) (deficiencyLabel d))):=by
  have h:=Nat.card_congr (quotientEquiv d P)
  rw [auxiliary_kernel_eq_deficiency] at h
  exact h

 theorem component_card_le_original (d : R→ Fin 5) (P : Wick.Pairing (id : Original d→ Original d)) :
    Nat.card (Quotient (imageSetoid (matching d P) Prod.fst))≤
      Nat.card (Quotient (imageSetoid P Sigma.fst)):=by
  rw [component_card_identity]
  let F : Quotient (imageSetoid P Sigma.fst)→
      Quotient (imageSetoid P Sigma.fst⊔imageSetoid (deficiencyMatching d) (deficiencyLabel d)):=
    Quotient.map id (fun _ _ h=>(le_sup_left : imageSetoid P Sigma.fst≤_) h)
  have hs : Function.Surjective F:=by
    intro C
    induction C using Quotient.inductionOn with
    | h r=>exact ⟨Quotient.mk _ r,rfl⟩
  exact Nat.card_le_card_of_surjective F hs

 theorem component_loss_le (d : R→ Fin 5) (P : Wick.Pairing (id : Original d→ Original d)) :
    Nat.card (Quotient (imageSetoid P Sigma.fst))≤
      Nat.card (Quotient (imageSetoid (matching d P) Prod.fst))+Nat.card (TwoRow d⊕OddRow d)/2:=by
  rw [component_card_identity]
  exact quotient_join_matching_loss_le (imageSetoid P Sigma.fst) (deficiencyMatching d) (deficiencyLabel d)

end EllipsoidFitting.Graph.MatchingEdges.DegreePadding

end

/-! ## `matching_degree_padding_count` -/

section

/-! # Component-sensitive count after genuine degree padding

The code is the actual padded cubic matching and its computed component
loss. That loss lies in the proven deficiency interval, so zero defects
have exactly one component-count choice. Restricting to original ports
recovers the original matching literally.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MatchingEdges.DegreePadding
open MatchingFiber CubicExploration
variable {R : Type} [Fintype R]

noncomputable def width (d : R→ Fin 5) : ℕ:=Nat.card (TwoRow d⊕OddRow d)/2

abbrev Family (d : R→ Fin 5) (c : ℕ):=
  {P : Wick.Pairing (id : Original d→ Original d)//Nat.card (Quotient (imageSetoid P Sigma.fst))=c}
abbrev Code (d : R→ Fin 5) (c : ℕ):=
  Σj : Fin (width d+1),CubicFamily (Row d) (c-j.val)

noncomputable def code (d : R→ Fin 5) (c : ℕ) (P : Family d c) : Code d c:=by
  let cp:=Nat.card (Quotient (imageSetoid (matching d P.val) Prod.fst))
  have hc:=component_card_le_original d P.val
  have hl:=component_loss_le d P.val
  rw [P.property] at hc hl
  refine ⟨⟨c-cp,by change c-cp< width d+1;dsimp only [width];dsimp only [cp] at *;omega⟩,
    ⟨matching d P.val,?_⟩⟩
  change cp=c-(c-cp)
  dsimp only [cp] at *
  omega

 theorem code_injective (d : R→ Fin 5) (c : ℕ) : Function.Injective (code d c):=by
  intro P U he
  have hp : matching d P.val=matching d U.val:=congrArg (fun C : Code d c=> C.2.val) he
  exact Subtype.ext (matching_injective d hp)

 theorem code_card_le (d : R→ Fin 5) (c : ℕ) (hR : 0< Fintype.card (Row d)) :
    Nat.card (Code d c)≤(width d+1)*
      (512^(Fintype.card (Row d))*(Fintype.card (Row d))^
        (3*Fintype.card (Row d)/2-2*(c-width d))):=by
  change Nat.card (Σj : Fin (width d+1),CubicFamily (Row d) (c-j.val))≤ _
  rw [Nat.card_sigma]
  calc
    _≤∑_j : Fin (width d+1),512^(Fintype.card (Row d))*(Fintype.card (Row d))^
        (3*Fintype.card (Row d)/2-2*(c-width d)):=by
      apply Finset.sum_le_sum
      intro j hj
      have h:=cubicFamily_card_le (R:=Row d) (c-j.val)
      apply h.trans
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right hR
      have hj':=j.isLt
      omega
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

 theorem family_card_le (d : R→ Fin 5) (c : ℕ) (hR : 0< Fintype.card (Row d)) :
    Nat.card (Family d c)≤(width d+1)*
      (512^(Fintype.card (Row d))*(Fintype.card (Row d))^
        (3*Fintype.card (Row d)/2-2*(c-width d))):=
  (Nat.card_le_card_of_injective (code d c) (code_injective d c)).trans (code_card_le d c hR)

 theorem width_le_two_rows (d : R→ Fin 5) : width d≤ Nat.card (TwoRow d):=by
  unfold width
  rw [Nat.card_sum,oddRow_card]
  by_cases ho : Odd (Fintype.card (TwoRow d))
  · rw [ite_eq_left ho, Nat.card_eq_fintype_card]
    have hn : 0< Fintype.card (TwoRow d):=by rcases ho with ⟨a,ha⟩;omega
    omega
  · rw [ite_eq_right ho]
    omega

 theorem width_le_noncubic (d : R→ Fin 5) : width d≤ Nat.card (NoncubicRow d):=by
  let F : TwoRow d→ NoncubicRow d:=fun r=>⟨r.val,by rw [r.property];decide⟩
  have hF : Function.Injective F:=by
    intro r s he
    have hv:=congrArg (fun x=>x.val) he
    change r.val=s.val at hv
    exact Subtype.ext hv
  exact (width_le_two_rows d).trans (Nat.card_le_card_of_injective F hF)

end EllipsoidFitting.Graph.MatchingEdges.DegreePadding

end

/-! ## `matching_physical_degree_padding` -/

section

/-! # Cubic padding on computed original physical fibers

The finite degree is computed from the actual original row map. Its
literal fiber chart transports the unchanged matching and preserves
its true generated row kernel. Thus the deterministic padding count
applies to physical ports, with exact replay of every original mate.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.DegreePadding
open MatchingFiber FiniteIncidence InitialRootedWick.RootSkeleton
variable {X R : Type} [Fintype X] [Fintype R]

noncomputable def physicalDegree (f : X→ R) (h4 : ∀r,Nat.card {x : X//f x=r}≤4) (r : R) : Fin 5:=
  ⟨Nat.card {x : X//f x=r},by have h:=h4 r;omega⟩

noncomputable def physicalFiberChart (f : X→ R) (h4 : ∀r,Nat.card {x : X//f x=r}≤4) (r : R) :
    {x : X//f x=r}≃ Fin (physicalDegree f h4 r).val:=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    exact (Nat.card_eq_fintype_card (α:={x : X//f x=r})).symm)

omit [Fintype R] in
noncomputable def physicalChart (f : X→ R) (h4 : ∀r,Nat.card {x : X//f x=r}≤4) :
    X≃ Original (physicalDegree f h4):=
  (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight (physicalFiberChart f h4))

 omit [Fintype R] in
 theorem physicalChart_row (f : X→ R) (h4 : ∀r,Nat.card {x : X//f x=r}≤4) (x : X) :
    (physicalChart f h4 x).1=f x:=rfl

omit [Fintype R] in
noncomputable def normalized (f : X→ R) (h4 : ∀r,Nat.card {x : X//f x=r}≤4)
    (P : Wick.Pairing (id : X→ X)) : Wick.Pairing (id : Original (physicalDegree f h4)→ Original (physicalDegree f h4)):=
  plainMatchingEquiv (physicalChart f h4) P

 omit [Fintype R] in
 theorem normalized_mate (f : X→ R) (h4 : ∀r,Nat.card {x : X//f x=r}≤4)
    (P : Wick.Pairing (id : X→ X)) (x : X) :
    (normalized f h4 P).val (physicalChart f h4 x)=physicalChart f h4 (P.val x):=
  plainMatchingEquiv_apply (physicalChart f h4) P x

 omit [Fintype R] in
 theorem normalized_setoid (f : X→ R) (h4 : ∀r,Nat.card {x : X//f x=r}≤4)
    (P : Wick.Pairing (id : X→ X)) : imageSetoid (normalized f h4 P) Sigma.fst=imageSetoid P f:=by
  apply le_antisymm
  · apply Setoid.eqvGen_le
    intro a b hg
    cases hg with
    | edge z=>
      obtain ⟨x,rfl⟩:=(physicalChart f h4).surjective z
      change (imageSetoid P f).r
        ((normalized f h4 P).val (physicalChart f h4 x)).1 (physicalChart f h4 x).1
      rw [normalized_mate,physicalChart_row,physicalChart_row]
      exact Relation.EqvGen.rel _ _ (EdgeStep.edge x)
  · apply Setoid.eqvGen_le
    intro a b hg
    cases hg with
    | edge x=>
      have h : (imageSetoid (normalized f h4 P) Sigma.fst).r
          ((normalized f h4 P).val (physicalChart f h4 x)).1 (physicalChart f h4 x).1:=
        Relation.EqvGen.rel _ _ (EdgeStep.edge (physicalChart f h4 x))
      rw [normalized_mate,physicalChart_row,physicalChart_row] at h
      exact h

abbrev PhysicalFamily (f : X→ R) (c : ℕ):=
  {P : Wick.Pairing (id : X→ X)//Nat.card (Quotient (imageSetoid P f))=c}

noncomputable def physicalFamilyCode (f : X→ R) (h4 : ∀r,Nat.card {x : X//f x=r}≤4)
    (c : ℕ) (P : PhysicalFamily f c) : Family (physicalDegree f h4) c:=
  ⟨normalized f h4 P.val,by rw [normalized_setoid];exact P.property⟩

 omit [Fintype R] in
 theorem physicalFamilyCode_injective (f : X→ R) (h4 : ∀r,Nat.card {x : X//f x=r}≤4)
    (c : ℕ) : Function.Injective (physicalFamilyCode f h4 c):=by
  intro P U he
  apply Subtype.ext
  exact (plainMatchingEquiv (physicalChart f h4)).injective (congrArg Subtype.val he)

 theorem physicalFamily_card_le (f : X→ R) (h4 : ∀r,Nat.card {x : X//f x=r}≤4)
    (c : ℕ) (hR : 0< Fintype.card R) :
    Nat.card (PhysicalFamily f c)≤(width (physicalDegree f h4)+1)*
      (512^(Fintype.card (Row (physicalDegree f h4)))*(Fintype.card (Row (physicalDegree f h4)))^
        (3*Fintype.card (Row (physicalDegree f h4))/2-2*(c-width (physicalDegree f h4)))):=by
  have hn : Nonempty R:=Fintype.card_pos_iff.mp hR
  obtain ⟨r⟩:=hn
  have hp : 0< Fintype.card (Row (physicalDegree f h4)):=Fintype.card_pos_iff.mpr ⟨Sum.inl r⟩
  exact (Nat.card_le_card_of_injective (physicalFamilyCode f h4 c)
    (physicalFamilyCode_injective f h4 c)).trans (family_card_le (physicalDegree f h4) c hp)

omit [Fintype X] in
noncomputable def physicalNoncubicEquiv (f : X→ R) (h4 : ∀r,Nat.card {x : X//f x=r}≤4) :
    NoncubicRow (physicalDegree f h4)≃{r : R//Nat.card {x : X//f x=r}≠3} where
  toFun r:=⟨r.val,fun h=> r.property (Fin.ext h)⟩
  invFun r:=⟨r.val,fun h=> r.property (congrArg Fin.val h)⟩
  left_inv r:=by apply Subtype.ext;rfl
  right_inv r:=by apply Subtype.ext;rfl

 omit [Fintype X] in
 theorem physical_width_le_noncubic (f : X→ R) (h4 : ∀r,Nat.card {x : X//f x=r}≤4) :
    width (physicalDegree f h4)≤ Nat.card {r : R//Nat.card {x : X//f x=r}≠3}:=
  (width_le_noncubic (physicalDegree f h4)).trans_eq (Nat.card_congr (physicalNoncubicEquiv f h4))

 omit [Fintype X] in
 theorem physical_row_card_le_noncubic (f : X→ R) (h4 : ∀r,Nat.card {x : X//f x=r}≤4) :
    Nat.card (Row (physicalDegree f h4))≤ Fintype.card R+Nat.card {r : R//Nat.card {x : X//f x=r}≠3}:=by
  have h:=row_card_le_original_add_noncubic (physicalDegree f h4)
  rw [Nat.card_congr (physicalNoncubicEquiv f h4)] at h
  exact h

 theorem physical_padded_original_mate (f : X→ R) (h4 : ∀r,Nat.card {x : X//f x=r}≤4)
    (P : Wick.Pairing (id : X→ X)) (x : X) :
    (matching (physicalDegree f h4) (normalized f h4 P)).val
      (original (physicalDegree f h4) (physicalChart f h4 x))=
        original (physicalDegree f h4) (physicalChart f h4 (P.val x)):=by
  rw [matching_original,normalized_mate]

end EllipsoidFitting.Graph.MatchingEdges.DegreePadding

end
