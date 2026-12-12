import graph.vertical.root.pair.geometry.anchored_seed
import graph.vertical.root.pair.geometry.join_slack

/-! # The actual zero-excess source seed, including introduced stems

Numerical witnesses prove the original no-common-mate property; the raw
seed itself contains none of their labels. At delta=q the proved angular
charge forces all root rows to have six slots and eliminates large PT
cells. The true anchored continuation ledger fixes the component power.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.AnchoredSeed
open InitialWrapHermite HorizontalSpaceSupport OriginalEstimatesProof MatchingFiber MatchingEdges RootPairAngular QuotientAnchorLedger
variable {B : Type} [Fintype B]

 theorem actual_class_identity (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l)
    (hrows : ∀C : Quotient (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)),
      2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) C).card) :
    anchoredContinuationCost (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)+
      2*rootClassCount τ k l P=Fintype.card B+
        addedRows (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l):=by
  have h:=anchoredContinuationCost_identity
    (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l) (fun C hC=> hrows C)
  have hc : rootClassCount τ k l P=
      (anchorClasses (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)).card:=
    rootClassQuotient_card _ _
  rw [roots_card,←hc] at h
  exact h

 omit [Fintype B] in
 theorem sameRaw_no_common {d m : ℕ} (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (next : B→ B) (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (Y : SameRawNumericLabels τ k l next P d m) :
    ∀z,P.val z≠(matching τ k l G).val z:=by
  let W : GlobalNumericPairing (productDegree τ k l)
      (productCoordinate τ l Y.sourceRows Y.sourceCircles (walkOutput l Y.walkRows)
        Y.outerLeft Y.outerRight (fun b=> pathLabels (Y.walkRows b) (Y.gramCircles b))):=⟨P,Y.preserving⟩
  exact matching_no_common_original_mate τ k l Y.sourceRows Y.sourceCircles Y.walkRows
    Y.gramCircles Y.outerLeft Y.outerRight W G Y.outer_distinct Y.gram_distinct

 theorem zero_excess_roots_six {q d m : ℕ} (τ : Fin (2*q)→ FramedShape)
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ) (G : ∀b,SourceGeometry (τ b))
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l nextIndex P d m)
    (hq : 0< q) (hδ : generatedClassDeficit τ k l nextIndex P=(q : ℤ)) : ∀b,k b≠0:=by
  have h:=root8_copies_card_le_twice_excess τ k l G P Y hq
  rw [hδ] at h
  have hcard : (actualRoot8Copies k).card=0:=by omega
  have he:=Finset.card_eq_zero.mp hcard
  intro b hb
  have hm : b∈actualRoot8Copies k:=by simp only [actualRoot8Copies,Finset.mem_filter,Finset.mem_univ,true_and,hb]
  rw [he] at hm
  simp at hm

 theorem zero_excess_no_large {q d m : ℕ} (τ : Fin (2*q)→ FramedShape)
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ) (G : ∀b,SourceGeometry (τ b))
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l nextIndex P d m)
    (hq : 0< q) (hδ : generatedClassDeficit τ k l nextIndex P=(q : ℤ)) :
    largePairSlots (rawSlotMatching τ k l P) (matching τ k l G)=∅:=by
  have h:=large_pair_slots_card_le_twenty_excess τ k l G P Y hq
  rw [hδ] at h
  exact Finset.card_eq_zero.mp (by omega)

noncomputable def zeroExcessCode {q d m : ℕ} (τ : Fin (2*q)→ FramedShape)
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ) (G : ∀b,SourceGeometry (τ b))
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l nextIndex P d m)
    (hq : 0< q) (hδ : generatedClassDeficit τ k l nextIndex P=(q : ℤ)) :
    UnionSeed τ k l G
      (addedRows (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l))
      (rootClassCount τ k l P):=
  actualUnionCode τ k l G P (sameRaw_no_common τ k l nextIndex G P Y)
    (zero_excess_no_large τ k l G P Y hq hδ) _ _ rfl rfl

 theorem zeroExcessCode_original_mate {q d m : ℕ} (τ : Fin (2*q)→ FramedShape)
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ) (G : ∀b,SourceGeometry (τ b))
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l nextIndex P d m)
    (hq : 0< q) (hδ : generatedClassDeficit τ k l nextIndex P=(q : ℤ))
    (z : GlobalSlots (productDegree τ k l))
    (hz : slotRow τ k l z∈anchoredSupport (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)) :
    decode τ k l G _ _ (zeroExcessCode τ k l G P Y hq hδ) z=some (P.val z):=
  actualUnionCode_decode τ k l G P (sameRaw_no_common τ k l nextIndex G P Y)
    (zero_excess_no_large τ k l G P Y hq hδ) _ _ rfl rfl z hz

 theorem zero_excess_addedRows_le_anchoredContinuation {q d m : ℕ} (τ : Fin (2*q)→ FramedShape)
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ) (G : ∀b,SourceGeometry (τ b))
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l nextIndex P d m)
    (hq : 0< q) (hδ : generatedClassDeficit τ k l nextIndex P=(q : ℤ))
    (hrows : ∀C : Quotient (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)),
      2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) C).card) :
    addedRows (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)≤
      anchoredContinuationCost (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l):=by
  have h:=actual_class_identity τ k l P hrows
  have hc:=seed_components_le_half τ k l G (zero_excess_roots_six τ k l G P Y hq hδ)
    (zeroExcessCode τ k l G P Y hq hδ).1.val
    (zeroExcessCode τ k l G P Y hq hδ).1.property.1
    (rootClassCount τ k l P) (zeroExcessCode τ k l G P Y hq hδ).2
  omega

 theorem zero_excess_seed_alphabet_with_factorial {q d m : ℕ} (τ : Fin (2*q)→ FramedShape)
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ) (G : ∀b,SourceGeometry (τ b))
    (P : RawPairing τ k l) (Y : SameRawNumericLabels τ k l nextIndex P d m)
    (hq : 0< q) (hδ : generatedClassDeficit τ k l nextIndex P=(q : ℤ))
    (hrows : ∀C : Quotient (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)),
      2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) C).card) :
    let M:=addedRows (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)
    let κ:=anchoredContinuationCost (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)
    Nat.card (UnionSeed τ k l G M (rootClassCount τ k l P))*M.factorial≤
      (Fintype.card (PhysicalRow τ l)-2*q)^M*
      ((512^(2*q)*(2*q)^((2*q)/2+κ-M))*(3*(2*q)+2*M)^M*2^(3*(2*q)+2*M)):=by
  simpa only [Fintype.card_fin] using unionSeed_card_mul_factorial_le τ k l G
    (zero_excess_roots_six τ k l G P Y hq hδ) _ (rootClassCount τ k l P) _
      (actual_class_identity τ k l P hrows)

/-- The input metadata is constructed from the original horizontal source,
not from a horizontal-shape premise on the introduced stem. -/
noncomputable def stemZeroExcessCode {q d m : ℕ} (σ : Fin (2*q)→ FramedShape)
    (r : Fin (2*q)→ℕ) (hσ : ∀b,ProperHorizontalShape (σ b))
    (k : Fin (2*q)→ Fin 3) (l : Fin (2*q)→ℕ)
    (P : RawPairing (stemFamily σ r) k l)
    (Y : SameRawNumericLabels (stemFamily σ r) k l nextIndex P d m)
    (hq : 0< q) (hδ : generatedClassDeficit (stemFamily σ r) k l nextIndex P=(q : ℤ)) :=
  zeroExcessCode (stemFamily σ r) k l (stemFamilySourceGeometry σ r hσ) P Y hq hδ

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.AnchoredSeed
