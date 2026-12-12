import graph.vertical.root.pair.root_internal_mate_exclusion
import graph.vertical.root.pair.generated.normal_source_boundary
import graph.vertical.root.pair.gram.normal_row_equiv
import graph.two.matching
import graph.vertical.root.pair.angular.dimension_gap
import graph.vertical.root.pair.row.circle_connectivity

/-!
# Six root partner

This module collects the following parts, each in its own section:

- `ghost_root_no_self`: A fully normal proper source excludes genuine ghost-root selfmates
- `root_partner_capacity`: Actual six-slot normal roots have another anchored root as partner
- `six_root_partner`: A genuine normal six-slot anchored root has an anchored root partner
-/

/-! ## `ghost_root_no_self` -/

section

/-! # A fully normal proper source excludes genuine ghost-root selfmates

Both literal boundary root H₁ factors transport into the other source copy.
The uncut active mark either aligns with an actual other-copy H₂ factor or
forces a boundary continuation, which true source-circle normality excludes.
The incoming pair is handled by its original unequal numerical coordinates.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

omit [Fintype B] in
private theorem ghostRootSlot_ext {τ : B→ FramedShape} {k : B→ Fin 3} {l : B→ℕ}
    (x y : GlobalSlots (productDegree τ k l)) (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨f,u⟩
  rcases y with ⟨g,v⟩
  change f=g at hf
  subst g
  have he : u=v:=Fin.ext hv
  subst v
  rfl

 omit [Fintype B] in
 theorem anchoredRootFixed_degree_one_boundary
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (b : B)
    (x : AnchoredRootFixedSlots (k b)) (h1 : productDegree τ k l (anchoredRootFixedSlot τ k l b x).1=1) :
    ∃v : Fin 2,anchoredRootFixedSlot τ k l b x=NormalMarkedGram.boundaryRootSlot τ k l b v := by
  rcases x with ⟨a,v⟩
  fin_cases a
  · change VerticalRootPairWick.extraDegree (k b) (2 : Fin 6)=1 at h1
    unfold VerticalRootPairWick.extraDegree at h1
    split_ifs at h1 <;> omega
  · change VerticalRootPairWick.extraDegree (k b) (3 : Fin 6)=1 at h1
    unfold VerticalRootPairWick.extraDegree at h1
    split_ifs at h1 <;> omega
  · refine ⟨0,?_⟩
    refine ghostRootSlot_ext _ _ ?_ ?_
    · rfl
    · have hv:=v.isLt
      change v.val<1 at hv
      change v.val=0
      omega
  · refine ⟨1,?_⟩
    refine ghostRootSlot_ext _ _ ?_ ?_
    · rfl
    · have hv:=v.isLt
      change v.val<1 at hv
      change v.val=0
      omega

 theorem generated_normal_ghost_root_no_internal_mate
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : B→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (hanchor : ∀b,A b (Fin.last (l b))=S b 0)
    (b : B) (hk : k b≠0) (hij : i b≠j b) (hD : ∀e,(D b e).1≠(D b e).2)
    (hR : ∀q : Fin (τ b).squares,
      (quotientPhysicalSupport (generatedRowSetoid τ k l W.val) (Quotient.mk _ (Sum.inl ⟨b,q⟩))).card=2)
    (hC : ∀c : Fin ((τ b).interior+2),
      (quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val) (Quotient.mk _ (sourcePhysicalCircle τ l ⟨b,c⟩))).card=2)
    (hroot : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l W.val) r=
      ghostRootClass τ l k W.val b}=2)
    (huncut : ¬HasCircleRowCut τ l k W.val
      (Quotient.mk (pretraceCircleSetoid τ k l W.val) (activeMarkedPhysicalCircle τ l k b)))
    (z : GlobalSlots (productDegree τ k l)) (hz : factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩) :
    factorRow τ l (W.val.val z).1≠Sum.inr ⟨b,Fin.last (l b)⟩ := by
  obtain ⟨g,hgb,hold,hboundary⟩:=generated_normal_source_boundary_root_mates_same_other_copy
    τ k l S C A D i j W hanchor b (hshape b) hR hC
  have hmark : ∃f : ProductFactor τ l,productDegree τ k l f=2 ∧f.1≠b ∧
      ∀u : Fin 2,(W.val.val (NormalMarkedGram.markSlot τ k l b (activeMarkedPort k b)
        (activeMarkedFactor_degree_two τ l k b) u)).1=f := by
    rcases normal_uncut_active_mark_other_copy_or_boundary τ k l S C A D i j W hshape hanchor b hroot huncut with
      h|⟨v,hv⟩
    · exact h
    · have hn:=hC (NormalMarkedGram.boundaryColumn (τ b) v)
      change (quotientPhysicalSupport (pretraceCircleSetoid τ k l W.val)
        (Quotient.mk _ (NormalMarkedGram.boundaryCircle τ l b v))).card=2 at hn
      omega
  obtain ⟨f,hf,hfb,hall⟩:=hmark
  have hfixed (x : AnchoredRootFixedSlots (k b)) :
      factorRow τ l (W.val.val (anchoredRootFixedSlot τ k l b x)).1≠Sum.inr ⟨b,Fin.last (l b)⟩ := by
    let w:=anchoredRootFixedSlot τ k l b x
    have hhi:=originalFactorDegree_le_two τ k l hshape w.1
    have hlo : 0< productDegree τ k l w.1:=lt_of_le_of_lt (Nat.zero_le _) w.2.isLt
    by_cases h2 : productDegree τ k l w.1=2
    · have hwf:=nonzeroRoot_degree_two_factor_eq_activeMark τ l k b hk w.1 h2
        (anchoredRootFixedSlot_row τ k l b x)
      let u : Fin 2:=⟨w.2.val,lt_of_lt_of_eq w.2.isLt h2⟩
      have hws : w=NormalMarkedGram.markSlot τ k l b (activeMarkedPort k b)
          (activeMarkedFactor_degree_two τ l k b) u:=ghostRootSlot_ext _ _ hwf rfl
      intro he
      have hmate : (W.val.val w).1=f:=
        (congrArg (fun t : GlobalSlots (productDegree τ k l)=>(W.val.val t).1) hws).trans (hall u)
      have hb : (W.val.val w).1.1=b:=
        (physicalRowCopy_factorRow τ l (W.val.val w).1).symm.trans (congrArg (physicalRowCopy τ l) he)
      exact hfb ((congrArg Sigma.fst hmate).symm.trans hb)
    · have h1 : productDegree τ k l w.1=1:=by omega
      obtain ⟨v,hv⟩:=anchoredRootFixed_degree_one_boundary τ k l b x h1
      intro he
      have hb : (W.val.val w).1.1=b:=
        (physicalRowCopy_factorRow τ l (W.val.val w).1).symm.trans (congrArg (physicalRowCopy τ l) he)
      have hbc : (W.val.val w).1.1=g:=
        (congrArg (fun t : GlobalSlots (productDegree τ k l)=>(W.val.val t).1.1) hv).trans (hboundary v)
      exact hgb (hbc.symm.trans hb)
  exact anchoredRoot_no_internal_mates_of_fixed_outside τ k l S C A D i j W b hij hD hfixed z hz

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `root_partner_capacity` -/

section

/-! # Actual six-slot normal roots have another anchored root as partner

Every original old source row and free nonfinal walk position is quartic.
A genuine root of nonzero sector has six original Gaussian slots. Once its
actual mates leave that physical row, a two-row generated fiber injects all
six original slots into its other physical row. That row must therefore be
another anchored root, rather than an arbitrary quartic receiver.
-/

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OuterTransfer
variable {B : Type} [Fintype B]

 omit [Fintype B] in
 theorem nonrootPhysicalRowSlots_card_four
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (r : PhysicalRow τ l) (hnot : ∀b,r≠Sum.inr ⟨b,Fin.last (l b)⟩) :
    Nat.card (PhysicalRowSlots τ k l r)=4 := by
  cases r with
  | inl r=>
    rcases r with ⟨b,q⟩
    rw [sourcePhysicalRowSlots_card]
    exact degreeFourRows_of_horizontalShape (hshape b) q q.isLt
  | inr r=>
    rcases r with ⟨b,q⟩
    induction q using Fin.lastCases with
    | last=>exact (hnot b rfl).elim
    | cast q=>exact freeRowSlots_card τ k l b q

 theorem normalRoot_partner_root_of_external_mates
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (hshape : ∀b,ProperHorizontalShape (τ b))
    (P : RawPairing τ k l) (b : B) (hk : k b≠0)
    (hcard : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=
      ghostRootClass τ l k P b}=2)
    (hout : ∀z : GlobalSlots (productDegree τ k l),factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩→
      factorRow τ l (P.val z).1≠Sum.inr ⟨b,Fin.last (l b)⟩) :
    ∃g : B,g≠b ∧
      (Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨g,Fin.last (l g)⟩)=ghostRootClass τ l k P b) ∧
      ∀z : GlobalSlots (productDegree τ k l),factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩→
        factorRow τ l (P.val z).1=Sum.inr ⟨g,Fin.last (l g)⟩ := by
  let R:=ghostRootClass τ l k P b
  let F:={r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=R}
  let a0 : F:=⟨Sum.inr ⟨b,Fin.last (l b)⟩,rfl⟩
  obtain ⟨a1,h10,hu⟩:=(Nat.card_eq_two_iff' a0).mp hcard
  have hne : a1.val≠Sum.inr ⟨b,Fin.last (l b)⟩:=by
    intro h
    exact h10 (Subtype.ext h)
  have hmates (z : GlobalSlots (productDegree τ k l)) (hz : factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩) :
      factorRow τ l (P.val z).1=a1.val := by
    have hc : Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l (P.val z).1)=R:=
      (Quotient.sound (generatedRowSetoid_mate τ k l P z)).trans (congrArg (Quotient.mk (generatedRowSetoid τ k l P)) hz)
    let a : F:=⟨factorRow τ l (P.val z).1,hc⟩
    have ha : a≠a0:=by intro h;exact hout z hz (congrArg Subtype.val h)
    exact congrArg Subtype.val (hu a ha)
  let f : AnchoredRootSlots τ k l b→ PhysicalRowSlots τ k l a1.val:=
    fun z=>⟨P.val z.val,hmates z.val z.property⟩
  have hf : Function.Injective f:=by
    intro z w h
    exact Subtype.ext (P.val.injective (congrArg Subtype.val h))
  have hcapacity:=Nat.card_le_card_of_injective f hf
  rw [anchoredRootSlots_card,ite_eq_right hk] at hcapacity
  have hex : ∃g : B,a1.val=Sum.inr ⟨g,Fin.last (l g)⟩:=by
    by_contra h
    push Not at h
    have hfour:=nonrootPhysicalRowSlots_card_four τ k l hshape a1.val h
    rw [hfour] at hcapacity
    omega
  obtain ⟨g,hg⟩:=hex
  refine ⟨g,?_,?_,?_⟩
  · intro h
    subst g
    exact hne hg
  · exact (congrArg (Quotient.mk (generatedRowSetoid τ k l P)) hg).symm.trans a1.property
  · intro z hz
    exact (hmates z hz).trans hg

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `six_root_partner` -/

section

/-! # A genuine normal six-slot anchored root has an anchored root partner

All non-root physical rows have four original slots. A true generated
row class of size two cannot contain one six-slot anchor and one such
quartic row when the anchor avoids the computed large PT support. The
proof uses the exact ten-slot obstruction, with no source-column type
exclusion. Sector-zero eight-slot root receivers remain possible.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges RootPairAngular
variable {B : Type} [Fintype B]
noncomputable local instance sixRootQuotientFintype {α : Type*} [Finite α] (r : Setoid α) :
    Fintype (Quotient r):=Fintype.ofFinite _

 theorem normal_six_root_partner_is_root
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (P : RawPairing τ k l)
    (hshape : ∀b,ProperHorizontalShape (τ b))
    (hPT : ∀z,P.val z≠(matching τ k l hshape).val z)
    (b : B) (hk : k b≠0)
    (hR : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=
      Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩)}=2)
    (hgood : ∀z : GlobalSlots (productDegree τ k l),
      factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩→
        z∉largePairSlots (rawSlotMatching τ k l P) (matching τ k l hshape)) :
    ∃g : B,g≠b ∧ Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨g,Fin.last (l g)⟩)=
      Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩):=by
  classical
  let f:=fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1
  let r : PhysicalRow τ l:=Sum.inr ⟨b,Fin.last (l b)⟩
  let R:=Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) r
  have hset : imageSetoid (rawSlotMatching τ k l P) f=generatedRowSetoid τ k l P:=
    rawSlotMatching_row_imageSetoid τ k l P
  have hcard : Nat.card {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R}=2:=by
    change Nat.card {a : PhysicalRow τ l //
      Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=
        Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) r}=2
    rw [hset]
    simpa only [r] using hR
  have hex : ∃s : PhysicalRow τ l,Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) s=R ∧ s≠r:=by
    by_contra hn
    have hall (s : {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R}) : s.val=r:=by
      by_contra hs
      exact hn ⟨s.val,s.property,hs⟩
    let : Subsingleton {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R}:=
      ⟨fun a c=>Subtype.ext ((hall a).trans (hall c).symm)⟩
    have hh : Nat.card {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R}≤1:=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  obtain ⟨s,hs,hsne⟩:=hex
  have hsgen : (generatedRowSetoid τ k l P).r s r:=hset ▸ (Quotient.exact hs)
  have hcover (a : PhysicalRow τ l) (ha : Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R) : a=r ∨ a=s:=by
    let ar : {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R}:=⟨r,rfl⟩
    let ss : {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R}:=⟨s,hs⟩
    have hne : ar≠ss:=fun h=>hsne (congrArg Subtype.val h).symm
    have heq : ({ar,ss} : Finset {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R})=Finset.univ:=by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ,←Nat.card_eq_fintype_card,hcard,Finset.card_pair hne]
    have hm : (⟨a,ha⟩ : {a : PhysicalRow τ l //Quotient.mk (imageSetoid (rawSlotMatching τ k l P) f) a=R})∈({ar,ss} : Finset _):=by
      rw [heq]
      exact Finset.mem_univ _
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.elim (fun h=>Or.inl (congrArg Subtype.val h)) (fun h=>Or.inr (congrArg Subtype.val h))
  have hr6 : Nat.card {z : GlobalSlots (productDegree τ k l) //f z=r}=6:=by
    exact (anchoredRootSlots_card τ k l b).trans (ite_eq_right hk)
  by_contra hn
  have hs4 : Nat.card {z : GlobalSlots (productDegree τ k l) //f z=s}=4:=by
    cases s with
    | inl a=>
      rcases a with ⟨g,q⟩
      exact (sourcePhysicalRowSlots_card τ k l g q).trans
        (degreeFourRows_of_horizontalShape (hshape g) q q.isLt)
    | inr a=>
      rcases a with ⟨g,q⟩
      by_cases hq : q.val< l g
      · let e : Fin (l g):=⟨q.val,hq⟩
        have he : q=e.castSucc:=Fin.ext rfl
        rw [he]
        exact freeRowSlots_card τ k l g e
      · have he : q=Fin.last (l g):=Fin.ext (by change q.val=l g;have hh:=q.isLt;omega)
        have hgb : g≠b:=by
          intro h
          subst g
          exact hsne (by simp only [r,he])
        exact False.elim (hn ⟨g,hgb,Quotient.sound (by simpa only [he,r] using hsgen)⟩)
  obtain ⟨z,hzr,hlarge⟩:=six_quartic_row_has_large_pair_slot (rawSlotMatching τ k l P)
    (matching τ k l hshape) hPT f (matching_row τ k l hshape) R r s hsne.symm rfl hs hcover hr6 hs4
  exact hgood z hzr hlarge

 theorem sameRaw_normal_six_root_partner_is_root
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l next P d m)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : B) (hk : k b≠0)
    (hR : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=
      Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩)}=2)
    (hgood : ∀z : GlobalSlots (productDegree τ k l),
      factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩→
        z∉largePairSlots (rawSlotMatching τ k l P) (matching τ k l hshape)) :
    ∃g : B,g≠b ∧ Quotient.mk (generatedRowSetoid τ k l P) (Sum.inr ⟨g,Fin.last (l g)⟩)=
      Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩):=by
  let W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l Y.sourceRows Y.sourceCircles (walkOutput l Y.walkRows)
        Y.outerLeft Y.outerRight (fun b=>pathLabels (Y.walkRows b) (Y.gramCircles b))):=⟨P,Y.preserving⟩
  exact normal_six_root_partner_is_root τ k l P hshape
    (matching_no_common_original_mate τ k l Y.sourceRows Y.sourceCircles Y.walkRows
      Y.gramCircles Y.outerLeft Y.outerRight W hshape Y.outer_distinct Y.gram_distinct) b hk hR hgood

private theorem sixRoot_two_class_cover {α : Type*} [Fintype α] (r : Setoid α)
    (a c : α) (hne : a≠c) (hac : Quotient.mk r c=Quotient.mk r a)
    (hcard : Nat.card {x : α //Quotient.mk r x=Quotient.mk r a}=2)
    (x : α) (hx : Quotient.mk r x=Quotient.mk r a) : x=a ∨ x=c:=by
  let u : {x : α //Quotient.mk r x=Quotient.mk r a}:=⟨a,rfl⟩
  let v : {x : α //Quotient.mk r x=Quotient.mk r a}:=⟨c,hac⟩
  have huv : u≠v:=fun h=>hne (congrArg Subtype.val h)
  have heq : ({u,v} : Finset {x : α //Quotient.mk r x=Quotient.mk r a})=Finset.univ:=by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,←Nat.card_eq_fintype_card,hcard,Finset.card_pair huv]
  have hm : (⟨x,hx⟩ : {x : α //Quotient.mk r x=Quotient.mk r a})∈({u,v} : Finset _):=by
    rw [heq]
    exact Finset.mem_univ _
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  exact hm.elim (fun h=>Or.inl (congrArg Subtype.val h)) (fun h=>Or.inr (congrArg Subtype.val h))

 theorem sameRaw_normal_six_root_mates_in_root_pair
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l next P d m)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (b : B) (hk : k b≠0)
    (hR : Nat.card {r : PhysicalRow τ l //Quotient.mk (generatedRowSetoid τ k l P) r=
      Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩)}=2)
    (hgood : ∀z : GlobalSlots (productDegree τ k l),
      factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩→
        z∉largePairSlots (rawSlotMatching τ k l P) (matching τ k l hshape)) :
    ∃g : B,g≠b ∧ (∀z : GlobalSlots (productDegree τ k l),
      factorRow τ l z.1=Sum.inr ⟨b,Fin.last (l b)⟩→
        factorRow τ l (P.val z).1=Sum.inr ⟨b,Fin.last (l b)⟩ ∨
          factorRow τ l (P.val z).1=Sum.inr ⟨g,Fin.last (l g)⟩):=by
  obtain ⟨g,hgb,hg⟩:=sameRaw_normal_six_root_partner_is_root τ k l next P Y hshape b hk hR hgood
  refine ⟨g,hgb,?_⟩
  intro z hz
  have hne : (Sum.inr ⟨b,Fin.last (l b)⟩ : PhysicalRow τ l)≠Sum.inr ⟨g,Fin.last (l g)⟩:=by
    intro h
    exact hgb (congrArg (physicalRowCopy τ l) h).symm
  have hp : Quotient.mk (generatedRowSetoid τ k l P) (factorRow τ l (P.val z).1)=
      Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩):=by
    exact (Quotient.sound (generatedRowSetoid_mate τ k l P z)).trans
      (congrArg (Quotient.mk (generatedRowSetoid τ k l P)) hz)
  exact sixRoot_two_class_cover (generatedRowSetoid τ k l P) _ _ hne hg hR _ hp

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
