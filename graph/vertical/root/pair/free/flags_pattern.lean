import graph.two.matching
import graph.vertical.root.pair.angular.dimension_gap
import graph.vertical.root.pair.singleton.row_exclusion
import graph.vertical.root.pair.geometry.gram_slot_transport
import graph.vertical.root.pair.masked.alternating_count

/-!
# Flags pattern

This module collects the following parts, each in its own section:

- `self_return_charge`: Genuine normal free-row returns are charged to the original deficit
- `flags_pattern`: Actual full-row support from the new free-position strip residual. Only free singleton flags are assumed. Original source and terminal-root rows are excluded by their genuine external mates, and the r
-/

/-! ## `self_return_charge` -/

section

/-! # Genuine normal free-row returns are charged to the original deficit

The exceptional set is computed from the actual raw matching and its
mate-generated physical-row quotient. Its cardinal is at most delta-q.
Outside it, a genuine normal row class avoiding the protected original
source/root rows has no actual within-row mate. No leading-pruning or
receiver-orientation premise is introduced.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges RootPairAngular
variable {B : Type} [Fintype B]

noncomputable local instance actualReturnQuotientFintype {α : Type*} [Finite α] (r : Setoid α) :
    Fintype (Quotient r):=Fintype.ofFinite _

noncomputable abbrev actualNormalRowReturnClasses (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) :=
  normalRowReturnClasses (rawSlotMatching τ k l P)
    (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)

noncomputable def imageProtectedSourceRows (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) : Finset (Quotient (imageSetoid (rawSlotMatching τ k l P)
      (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1))) :=
  Finset.univ.image (fun x : Σb : B,Fin ((τ b).squares+1)=>
    Quotient.mk _ (protectedSourcePhysicalRow τ l x.1 x.2))

 theorem image_unprotected_row_class_slot_degree_four
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (P : RawPairing τ k l)
    (R : Quotient (imageSetoid (rawSlotMatching τ k l P)
      (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)))
    (hprotect : R∉imageProtectedSourceRows τ k l P)
    (r : PhysicalRow τ l) (hr : Quotient.mk _ r=R) :
    Nat.card {z : GlobalSlots (productDegree τ k l) //factorRow τ l z.1=r}=4:=by
  have hnot (b : B) (a : Fin ((τ b).squares+1)) :
      Quotient.mk (imageSetoid (rawSlotMatching τ k l P)
        (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1))
        (protectedSourcePhysicalRow τ l b a)≠R:=by
    intro h
    exact hprotect (Finset.mem_image.mpr ⟨⟨b,a⟩,Finset.mem_univ _,h⟩)
  cases r with
  | inl r=>
    rcases r with ⟨b,q⟩
    exact False.elim (hnot b q.succ hr)
  | inr r=>
    rcases r with ⟨b,q⟩
    by_cases hq : q.val< l b
    · let e : Fin (l b):=⟨q.val,hq⟩
      have he : q=e.castSucc:=Fin.ext rfl
      rw [he]
      exact freeRowSlots_card τ k l b e
    · have he : q=Fin.last (l b):=Fin.ext (by change q.val=l b;have h:=q.isLt;omega)
      exact False.elim (hnot b 0 (by simpa only [protectedSourcePhysicalRow,Fin.cases_zero,he] using hr))

 theorem actual_normal_free_row_mate_crosses_of_not_return
    (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ) (P : RawPairing τ k l)
    (R : Quotient (imageSetoid (rawSlotMatching τ k l P)
      (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)))
    (hR : Nat.card {r : PhysicalRow τ l //Quotient.mk _ r=R}=2)
    (hprotect : R∉imageProtectedSourceRows τ k l P)
    (hgood : R∉actualNormalRowReturnClasses τ k l P)
    (z : GlobalSlots (productDegree τ k l)) (hz : Quotient.mk _ (factorRow τ l z.1)=R) :
    factorRow τ l (P.val z).1≠factorRow τ l z.1:=by
  intro hself
  apply hgood
  change R∈normalRowReturnClasses (rawSlotMatching τ k l P)
    (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)
  simp only [normalRowReturnClasses,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨hR,image_unprotected_row_class_slot_degree_four τ k l P R hprotect,⟨z,hz,hself⟩⟩

 theorem actual_normal_row_returns_card_le_deficit_sub_trace_order
    {q d m : ℕ} (τ : Fin (2*q)→ FramedShape) (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ)
    (S : ∀b,Fin ((τ b).squares+1)↪Fin m) (C : ∀b,Fin ((τ b).interior+4)↪Fin d)
    (A : ∀b,Fin (l b+1)→ Fin m) (D : ∀b,Fin (l b)→ Fin d×Fin d) (i j : Fin (2*q)→ Fin d)
    (W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l S C (walkOutput l A) i j (fun b=>pathLabels (A b) (D b))))
    (hshape : ∀b,ProperHorizontalShape (τ b)) (hq : 0< q)
    (hij : ∀b,i b≠j b) (hD : ∀b e,(D b e).1≠(D b e).2) :
    ((actualNormalRowReturnClasses τ k l W.val).card : ℤ)≤
      generatedClassDeficit τ k l nextIndex W.val-(q : ℤ):=by
  have h:=four_mul_normalRowReturns_add_components_le_slots
    (rawSlotMatching τ k l W.val) (matching τ k l hshape)
    (matching_no_common_original_mate τ k l S C A D i j W hshape hij hD)
    (fun z : GlobalSlots (productDegree τ k l)=>factorRow τ l z.1)
    (matching_row τ k l hshape)
  have hs:=originalSlot_card_add_ghosts τ k l hshape
  have hc:=angular_pair_slack_charge τ k l W.val hshape (by omega : 0<2*q)
  change 4*(actualNormalRowReturnClasses τ k l W.val).card+
    4*Nat.card (Quotient (pairSetoid (rawSlotMatching τ k l W.val) (matching τ k l hshape)))≤
      Nat.card (GlobalSlots (productDegree τ k l)) at h
  omega

end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `flags_pattern` -/

section

/-! Actual full-row support from the new free-position strip residual.
Only free singleton flags are assumed. Original source and terminal-root
rows are excluded by their genuine external mates, and the resulting
original matching belongs to the actual fixed-kappa pattern family. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite HorizontalSpaceSupport MatchingEdges
variable {B : Type} [Fintype B] {d m : ℕ}

theorem sameRaw_rowSupport_card_ge_two_of_no_free_singletons
    (τ : B → FramedShape) (k : B → Fin 3) (l : B → ℕ) (next : B → B)
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l next P d m)
    (hrows : ∀ b (q : Fin (τ b).squares),
      0<∑ c : Fin ((τ b).interior+2),(τ b).edge q c)
    (hf : ∀ b (q : Fin (l b)),¬GeneratedFreeSingleton τ k l P b q)
    (Q : Quotient (generatedRowSetoid τ k l P)) :
    2≤(quotientPhysicalSupport (generatedRowSetoid τ k l P) Q).card := by
  have he:=generatedSingletonRows_eq_empty_of_no_free_singleton τ k l
    Y.sourceRows Y.sourceCircles Y.walkRows Y.gramCircles Y.outerLeft Y.outerRight
    Y.pairing hrows Y.outer_distinct Y.gram_distinct hf
  change generatedSingletonRows τ k l P=∅ at he
  have hp:=Finset.card_pos.mpr (quotientPhysicalSupport_nonempty (generatedRowSetoid τ k l P) Q)
  have hn : (quotientPhysicalSupport (generatedRowSetoid τ k l P) Q).card≠1 := by
    intro h1
    have hm : Q∈generatedSingletonRows τ k l P:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩
    rw [he] at hm
    exact Finset.notMem_empty Q hm
  omega

namespace RootPairTrace.MaskedAlternating.Profile
open MatchingFiber RootPairAngular QuotientAnchorLedger
variable {N : ℕ}

noncomputable def actualMaskSize (τ : Fin N → FramedShape) (k : Fin N → Fin 3)
    (l : Fin N → ℕ) (G : ∀ b,SourceGeometry (τ b)) (P : RawPairing τ k l) : ℕ :=
  (MaskedSeed.actualMask τ k l G P).card

noncomputable def actualAddedSize (τ : Fin N → FramedShape) (k : Fin N → Fin 3)
    (l : Fin N → ℕ) (G : ∀ b,SourceGeometry (τ b)) (P : RawPairing τ k l) : ℕ :=
  addedRows (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
    (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P))

noncomputable def actualAnchorCost (τ : Fin N → FramedShape) (k : Fin N → Fin 3)
    (l : Fin N → ℕ) (G : ∀ b,SourceGeometry (τ b)) (P : RawPairing τ k l) : ℕ :=
  anchoredContinuationCost (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
    (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P))

theorem sameRaw_imageRowSupport_card_ge_two_of_no_free_singletons
    (τ : Fin N → FramedShape) (k : Fin N → Fin 3) (l : Fin N → ℕ) (next : Fin N → Fin N)
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l next P d m)
    (G : ∀ b,SourceGeometry (τ b))
    (hf : ∀ b (q : Fin (l b)),¬GeneratedFreeSingleton τ k l P b q) :
    ∀ Q : Quotient (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)),
      2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P)
        (AnchoredSeed.slotRow τ k l)) Q).card := by
  change ∀ Q : Quotient (imageSetoid (rawSlotMatching τ k l P)
      (fun z : GlobalSlots (productDegree τ k l) => factorRow τ l z.1)),
    2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P)
      (fun z : GlobalSlots (productDegree τ k l) => factorRow τ l z.1)) Q).card
  rw [rawSlotMatching_row_imageSetoid]
  intro Q
  apply sameRaw_rowSupport_card_ge_two_of_no_free_singletons τ k l next P Y _ hf Q
  intro b q
  have he : (∑ c : Fin ((τ b).interior+2),(τ b).edge q c)=4 :=
    (G b).degreeFourRows q q.isLt
  rw [he]
  norm_num

noncomputable def sameRawPattern (τ : Fin N → FramedShape) (k : Fin N → Fin 3)
    (l : Fin N → ℕ) (next : Fin N → Fin N) (P : RawPairing τ k l)
    (Y : SameRawNumericLabels τ k l next P d m) (G : ∀ b,SourceGeometry (τ b))
    (hf : ∀ b (q : Fin (l b)),¬GeneratedFreeSingleton τ k l P b q) :
    Pattern τ k l G (actualMaskSize τ k l G P) (actualAddedSize τ k l G P)
      (actualAnchorCost τ k l G P) where
  raw:=P
  noCommon:=matching_no_common_original_mate τ k l Y.sourceRows Y.sourceCircles
    Y.walkRows Y.gramCircles Y.outerLeft Y.outerRight Y.pairing G Y.outer_distinct Y.gram_distinct
  rows:=sameRaw_imageRowSupport_card_ge_two_of_no_free_singletons τ k l next P Y G hf
  maskCard:=rfl
  added:=rfl
  continuation:=rfl

theorem sameRawPattern_raw (τ : Fin N → FramedShape) (k : Fin N → Fin 3)
    (l : Fin N → ℕ) (next : Fin N → Fin N) (P : RawPairing τ k l)
    (Y : SameRawNumericLabels τ k l next P d m) (G : ∀ b,SourceGeometry (τ b))
    (hf : ∀ b (q : Fin (l b)),¬GeneratedFreeSingleton τ k l P b q) :
    (sameRawPattern τ k l next P Y G hf).raw=P := rfl

end RootPairTrace.MaskedAlternating.Profile
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
