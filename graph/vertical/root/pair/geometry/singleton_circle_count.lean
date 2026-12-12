import graph.vertical.root.pair.geometry.join_slack
import graph.vertical.root.pair.free.flags_pattern
import graph.vertical.root.pair.geometry.gram_slot_transport
import graph.vertical.root.pair.single.edge_mate_exclusion
import graph.vertical.root.pair.free.pruning
import graph.two.slot_row_mate_recovery
import graph.vertical.root.pair.single.gram
import graph.vertical.root.pair.pretrace.ghost_budget

/-!
# Singleton circle count

This module collects the following parts, each in its own section:

- `row_return_charge`: Original non-root row returns are paid by angular excess
- `single_gram_charge`: A residual singleton Gram circle consumes genuine angular excess
- `single_gram_budget`: The actual residual singleton-Gram domain is bounded by angular slack
- `singleton_circle_count`: Every true singleton coordinate class of a loop-free actual root-pair word is either an actual source ghost or has a distinct original large-PT slot. The constructed source geometry includes genuine i
-/

/-! ## `row_return_charge` -/

section

/-! # Original non-root row returns are paid by angular excess

The excluded source domain consists only of the anchored root classes.
Every old source or introduced backbone row is genuinely quartic by the
constructed source geometry. No numerical free-label injectivity is used.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges
variable {B : Type} [Fintype B]
noncomputable local instance geometryReturnFintype {α : Type*} [Finite α] (r : Setoid α) :
    Fintype (Quotient r):=Fintype.ofFinite _

noncomputable def imageAnchoredRootRows (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) : Finset (Quotient (imageSetoid (rawSlotMatching τ k l P)
      (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1))) :=
  Finset.univ.image (fun b : B=>Quotient.mk _ (Sum.inr ⟨b,Fin.last (l b)⟩))

 theorem image_nonroot_row_class_slot_degree_four
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (G : ∀b,SourceGeometry (τ b))
    (P : RawPairing τ k l)
    (R : Quotient (imageSetoid (rawSlotMatching τ k l P)
      (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)))
    (hroot : R∉imageAnchoredRootRows τ k l P)
    (r : PhysicalRow τ l) (hr : Quotient.mk _ r=R) :
    Nat.card {z : GlobalSlots (productDegree τ k l) //factorRow τ l z.1=r}=4:=by
  cases r with
  | inl a=>
    rcases a with ⟨b,q⟩
    exact (sourcePhysicalRowSlots_card τ k l b q).trans ((G b).degreeFourRows q q.isLt)
  | inr a=>
    rcases a with ⟨b,q⟩
    by_cases hq : q.val< l b
    · let e : Fin (l b):=⟨q.val,hq⟩
      have he : q=e.castSucc:=Fin.ext rfl
      rw [he]
      exact freeRowSlots_card τ k l b e
    · have he : q=Fin.last (l b):=Fin.ext (by change q.val=l b;have h:=q.isLt;omega)
      apply False.elim
      apply hroot
      apply Finset.mem_image.mpr
      exact ⟨b,Finset.mem_univ _,by simpa only [he] using hr⟩

 theorem actual_normal_nonroot_row_mate_crosses_of_not_return
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (G : ∀b,SourceGeometry (τ b))
    (P : RawPairing τ k l)
    (R : Quotient (imageSetoid (rawSlotMatching τ k l P)
      (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)))
    (hR : Nat.card {r : PhysicalRow τ l //Quotient.mk _ r=R}=2)
    (hroot : R∉imageAnchoredRootRows τ k l P)
    (hgood : R∉actualNormalRowReturnClasses τ k l P)
    (z : GlobalSlots (productDegree τ k l)) (hz : Quotient.mk _ (factorRow τ l z.1)=R) :
    factorRow τ l (P.val z).1≠factorRow τ l z.1:=by
  intro hself
  apply hgood
  change R∈normalRowReturnClasses (rawSlotMatching τ k l P)
    (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)
  simp only [normalRowReturnClasses,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨hR,image_nonroot_row_class_slot_degree_four τ k l G P R hroot,⟨z,hz,hself⟩⟩

 theorem actual_normal_row_returns_card_le_excess
    {q d m : ℕ} (τ : Fin (2*q)→ FramedShape) (k : Fin (2*q)→ Fin 3)
    (l : Fin (2*q)→ℕ) (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (Y : SameRawNumericLabels τ k l nextIndex P d m) (hq : 0< q) :
    ((actualNormalRowReturnClasses τ k l P).card : ℤ)≤
      generatedClassDeficit τ k l nextIndex P-(q : ℤ):=by
  let W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l Y.sourceRows Y.sourceCircles (walkOutput l Y.walkRows)
        Y.outerLeft Y.outerRight (fun b=>pathLabels (Y.walkRows b) (Y.gramCircles b))):=⟨P,Y.preserving⟩
  have h:=four_mul_normalRowReturns_add_components_le_slots
    (rawSlotMatching τ k l P) (matching τ k l G)
    (matching_no_common_original_mate τ k l Y.sourceRows Y.sourceCircles Y.walkRows
      Y.gramCircles Y.outerLeft Y.outerRight W G Y.outer_distinct Y.gram_distinct)
    (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)
    (matching_row τ k l G)
  have hc:=original_slot_surplus_le_four_excess τ k l G P hq
  change 4*(actualNormalRowReturnClasses τ k l P).card+
    4*Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l P) (matching τ k l G)))≤
      Nat.card (GlobalSlots (productDegree τ k l)) at h
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end

/-! ## `single_gram_charge` -/

section

/-! # A residual singleton Gram circle consumes genuine angular excess

Outside the computed large PT support the original mate commutes with
the angular flip. A singleton coordinate therefore forces the other
coordinate's literal endpoint mate too, giving an actual forbidden loop
ear. All statements retain the original matching and numerical labels.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges RootPairAngular
variable {B : Type} [Fintype B]

 theorem singleton_gram_not_loop_has_large_pair_slot
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (P : RawPairing τ k l) (G : ∀b,SourceGeometry (τ b))
    (hPT : ∀z,P.val z≠(matching τ k l G).val z)
    (b : B) (e : Fin (l b)) (u : Fin 2)
    (hs : ∀x : PhysicalCircle τ l,(generatedCircleSetoid τ k l next P).r x
      (Sum.inr (Sum.inr ⟨b,e,u⟩))→ x=Sum.inr (Sum.inr ⟨b,e,u⟩))
    (hnloop : ¬∀v : Fin 2,∀x : PhysicalCircle τ l,(generatedCircleSetoid τ k l next P).r x
      (Sum.inr (Sum.inr ⟨b,e,v⟩))→ x=Sum.inr (Sum.inr ⟨b,e,v⟩)) :
    freeOutgoingSlot τ k l b e u∈largePairSlots (rawSlotMatching τ k l P) (matching τ k l G):=by
  classical
  by_contra hn
  have hc:=pairMatchings_commute_of_not_mem_largePairSlots (rawSlotMatching τ k l P)
    (matching τ k l G) hPT (freeOutgoingSlot τ k l b e u) hn
  have hm:=gram_singleton_circle_left_mate τ k l next P b e u hs
  change P.val ((matching τ k l G).val (freeOutgoingSlot τ k l b e u))=
    (matching τ k l G).val (P.val (freeOutgoingSlot τ k l b e u)) at hc
  rw [matching_freeOutgoingSlot τ k l G b e u,hm,
    matching_gramEdgeRightSlot τ k l G b e u] at hc
  apply hnloop
  intro v x hx
  have hv : v=u ∨ v=Equiv.swap (0 : Fin 2) 1 u:=by
    fin_cases u <;> fin_cases v <;> decide
  rcases hv with rfl|hv
  · exact hs x hx
  · subst v
    exact gram_circle_singleton_of_endpoint_mate τ k l next P b e (Equiv.swap 0 1 u) hc x hx

 theorem reduced_singleton_gram_left_mem_large_pair_slots
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (X : ProtectedFreeEar.Word τ k next d m l) (G : ∀b,SourceGeometry (τ b))
    (hred : ProtectedFreePruning.Reduced τ k next X) (b : B) (e : Fin (l b)) (u : Fin 2)
    (hs : ∀x : PhysicalCircle τ l,(generatedCircleSetoid τ k l next X.1).r x
      (Sum.inr (Sum.inr ⟨b,e,u⟩))→ x=Sum.inr (Sum.inr ⟨b,e,u⟩)) :
    freeOutgoingSlot τ k l b e u∈largePairSlots (rawSlotMatching τ k l X.1) (matching τ k l G):=by
  let Y:=X.2
  let W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l Y.sourceRows Y.sourceCircles (walkOutput l Y.walkRows)
        Y.outerLeft Y.outerRight (fun b=>pathLabels (Y.walkRows b) (Y.gramCircles b))):=⟨X.1,Y.preserving⟩
  exact singleton_gram_not_loop_has_large_pair_slot τ k l next X.1 G
    (matching_no_common_original_mate τ k l Y.sourceRows Y.sourceCircles Y.walkRows
      Y.gramCircles Y.outerLeft Y.outerRight W G Y.outer_distinct Y.gram_distinct)
    b e u hs (hred.1 b e)

 theorem reduced_singleton_gram_slot_mem_large_pair_slots
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (X : ProtectedFreeEar.Word τ k next d m l) (G : ∀b,SourceGeometry (τ b))
    (hred : ProtectedFreePruning.Reduced τ k next X) (b : B) (e : Fin (l b)) (u : Fin 2)
    (hs : ∀x : PhysicalCircle τ l,(generatedCircleSetoid τ k l next X.1).r x
      (Sum.inr (Sum.inr ⟨b,e,u⟩))→ x=Sum.inr (Sum.inr ⟨b,e,u⟩))
    (z : GlobalSlots (productDegree τ k l)) (hz : factorCircle τ l z.1=Sum.inr (Sum.inr ⟨b,e,u⟩)) :
    z∈largePairSlots (rawSlotMatching τ k l X.1) (matching τ k l G):=by
  have hl:=reduced_singleton_gram_left_mem_large_pair_slots τ k l next X G hred b e u hs
  rcases gramPhysicalCircle_slots τ k l b e u z hz with rfl|hz
  · exact hl
  · have hP : Quotient.mk (pairSetoid (rawSlotMatching τ k l X.1) (matching τ k l G))
        (gramEdgeRightSlot τ k l b e u)=Quotient.mk _ (freeOutgoingSlot τ k l b e u):=by
      rw [←gram_singleton_circle_left_mate τ k l next X.1 b e u hs]
      exact Quotient.sound ((le_sup_left : matchingSetoid (rawSlotMatching τ k l X.1)≤
        pairSetoid (rawSlotMatching τ k l X.1) (matching τ k l G)) (Or.inr rfl))
    rw [hz]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [hP]
      exact (Finset.mem_filter.mp hl).2⟩

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end

/-! ## `single_gram_budget` -/

section

/-! # The actual residual singleton-Gram domain is bounded by angular slack

Each selected physical Gram circle contributes its two literal original
slots. These fibers are disjoint and both slots belong to the computed
large PT support. No independent choice of singleton positions is counted.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges RootPairAngular
variable {B : Type} [Fintype B]

 theorem twice_singleton_gram_card_le_large_pair_slots
    {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (next : B→ B)
    (X : ProtectedFreeEar.Word τ k next d m l) (G : ∀b,SourceGeometry (τ b))
    (hred : ProtectedFreePruning.Reduced τ k next X) :
    2*(actualSingletonGramCircles τ k l next X.1).card≤
      (largePairSlots (rawSlotMatching τ k l X.1) (matching τ k l G)).card:=by
  classical
  let S:=actualSingletonGramCircles τ k l next X.1
  let F:=Σg : S,CircleSlotFiber τ k l (Sum.inr (Sum.inr g.val))
  have hlarge (g : S) (z : CircleSlotFiber τ k l (Sum.inr (Sum.inr g.val))) :
      z.val∈largePairSlots (rawSlotMatching τ k l X.1) (matching τ k l G):=by
    exact reduced_singleton_gram_slot_mem_large_pair_slots τ k l next X G hred
      g.val.1 g.val.2.1 g.val.2.2 (Finset.mem_filter.mp g.property).2 z.val z.property
  let E : F↪{z : GlobalSlots (productDegree τ k l) //
      z∈largePairSlots (rawSlotMatching τ k l X.1) (matching τ k l G)}:=
    ⟨fun z=>⟨z.2.val,hlarge z.1 z.2⟩,by
      rintro ⟨g,z⟩ ⟨h,w⟩ he
      have hzw : z.val=w.val:=congrArg Subtype.val he
      have hgh : g=h:=by
        apply Subtype.ext
        apply Sum.inr.inj
        apply Sum.inr.inj
        exact z.property.symm.trans ((congrArg (fun z : GlobalSlots (productDegree τ k l)=>factorCircle τ l z.1) hzw).trans w.property)
      subst h
      exact congrArg (Sigma.mk g) (Subtype.ext hzw)⟩
  have hcard : Nat.card F=2*S.card:=by
    rw [Nat.card_sigma]
    calc
      _=∑_g : S,2:=by
        apply Finset.sum_congr rfl
        intro g _
        exact gramCircleSlotFiber_card τ k l g.val.1 g.val.2.1 g.val.2.2
      _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id];omega
  have he:=Nat.card_le_card_of_injective E E.injective
  simpa only [hcard,Nat.card_eq_fintype_card,Fintype.card_coe] using he

 theorem reduced_singleton_gram_card_le_ten_excess
    {q d m : ℕ} (τ : Fin (2*q)→ FramedShape) (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ)
    (X : ProtectedFreeEar.Word τ k nextIndex d m l) (G : ∀b,SourceGeometry (τ b))
    (hq : 0< q) (hred : ProtectedFreePruning.Reduced τ k nextIndex X) :
    ((actualSingletonGramCircles τ k l nextIndex X.1).card : ℤ)≤
      10*(generatedClassDeficit τ k l nextIndex X.1-(q : ℤ)):=by
  have hs:=twice_singleton_gram_card_le_large_pair_slots τ k l nextIndex X G hred
  have hl:=large_pair_slots_card_le_twenty_excess τ k l G X.1 X.2 hq
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end

/-! ## `singleton_circle_count` -/

section

/-! Every true singleton coordinate class of a loop-free actual root-pair
word is either an actual source ghost or has a distinct original large-PT
slot. The constructed source geometry includes genuine introduced stems. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingEdges MatchingFiber
variable {B : Type} [Fintype B]
noncomputable local instance rootPairSingletonCountQuotientFintype {V : Type*} [Finite V]
    (r : Setoid V) : Fintype (Quotient r):=Fintype.ofFinite _

 theorem singletonCircles_card_le_largePairSlots_add_sourceGhost {d m : ℕ}
    (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
    (G : ∀ b,SourceGeometry (τ b)) (X : ProtectedFreeEar.Word τ k next d m l)
    (hloop : ∀ b (e : Fin (l b)),¬ProtectedFreeEar.loopAt τ k next X b e) :
    (generatedSingletonCircles τ k l next X.1).card≤
      (largePairSlots (rawSlotMatching τ k l X.1) (matching τ k l G)).card+Nat.card (SourceGhost τ k):=by
  let Y:=X.2
  let W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l Y.sourceRows Y.sourceCircles (walkOutput l Y.walkRows)
        Y.outerLeft Y.outerRight (fun b => pathLabels (Y.walkRows b) (Y.gramCircles b))):=⟨X.1,Y.preserving⟩
  have hPT:=matching_no_common_original_mate τ k l Y.sourceRows Y.sourceCircles Y.walkRows
    Y.gramCircles Y.outerLeft Y.outerRight W G Y.outer_distinct Y.gram_distinct
  let r:=generatedCircleSetoid τ k l next X.1
  let L:=largePairSlots (rawSlotMatching τ k l X.1) (matching τ k l G)
  let Q:={q : Quotient r //q∈generatedSingletonCircles τ k l next X.1}
  let Z:={z : GlobalSlots (productDegree τ k l) //z∈L} ⊕ SourceGhost τ k
  let anchor : Z → Quotient r:=Sum.elim (fun z => Quotient.mk r (factorCircle τ l z.val.1))
    (fun c => Quotient.mk r (Sum.inl c.val))
  have ha (q : Q) : ∃ z : Z,anchor z=q.val:=by
    have hs : (quotientPhysicalSupport r q.val).card=1:=(Finset.mem_filter.mp q.property).2
    have hc : ∀ c : PhysicalCircle τ l,r.r c q.val.out → c=q.val.out:=
      (quotientPhysicalSupport_card_one_iff r q.val.out).mp (by rw [Quotient.out_eq];exact hs)
    have hout : Quotient.mk r q.val.out=q.val:=Quotient.out_eq q.val
    cases he : q.val.out with
    | inl c=>
      by_cases hg : sourceCircleGhost (τ c.1) (k c.1) c.2
      · refine ⟨Sum.inr ⟨c,hg⟩,?_⟩
        change Quotient.mk r (Sum.inl c)=q.val
        exact (congrArg (Quotient.mk r) he).symm.trans hout
      · obtain ⟨z,hz⟩:=SourceGeometry.sourceCircle_has_original_slot τ k l G c.1 c.2 hg
        have hn:=protected_source_slot_mate_circle_ne τ k l Y.sourceRows Y.sourceCircles Y.walkRows
          Y.gramCircles Y.outerLeft Y.outerRight W z c.1 c.2 hz
        have hr : r.r (factorCircle τ l (X.1.val z).1) q.val.out:=by
          rw [he,←hz]
          exact generatedCircleSetoid_mate τ k l next X.1 z
        exact (hn ((hc _ hr).trans he)).elim
    | inr c=>cases c with
      | inl c=>
        obtain ⟨a,hne,hr⟩:=OuterTransfer.pretrace_outer_has_other τ k l X.1 c.1 c.2
        have hg : r.r a q.val.out:=by
          rw [he]
          exact OuterTransfer.pretraceCircleSetoid_le_generated τ k l next X.1 hr
        exact (hne ((hc _ hg).trans he)).elim
      | inr c=>
        have hsingle : ∀ a : PhysicalCircle τ l,(generatedCircleSetoid τ k l next X.1).r a
            (Sum.inr (Sum.inr c)) → a=Sum.inr (Sum.inr c):=by
          intro a hr
          rw [←he] at hr
          exact (hc a hr).trans he
        let z:=freeOutgoingSlot τ k l c.1 c.2.1 c.2.2
        have hz : factorCircle τ l z.1=Sum.inr (Sum.inr c):=freeOutgoingSlot_circle τ k l c.1 c.2.1 c.2.2
        have hl : z∈L:=singleton_gram_not_loop_has_large_pair_slot τ k l next X.1 G hPT
          c.1 c.2.1 c.2.2 hsingle (hloop c.1 c.2.1)
        refine ⟨Sum.inl ⟨z,hl⟩,?_⟩
        change Quotient.mk r (factorCircle τ l z.1)=q.val
        rw [hz,←he]
        exact hout
  let enc : Q → Z:=fun q => Classical.choose (ha q)
  have hi : Function.Injective enc:=by
    intro q t he
    apply Subtype.ext
    exact (Classical.choose_spec (ha q)).symm.trans
      ((congrArg anchor he).trans (Classical.choose_spec (ha t)))
  have hcard:=Nat.card_le_card_of_injective enc hi
  have hQ : Nat.card Q=(generatedSingletonCircles τ k l next X.1).card:=by
    simp only [Q,Nat.card_eq_fintype_card,Fintype.card_coe]
  have hZ : Nat.card Z=L.card+Nat.card (SourceGhost τ k):=by
    rw [Nat.card_sum]
    congr 1
    simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [hQ,hZ] at hcard
  exact hcard

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end
