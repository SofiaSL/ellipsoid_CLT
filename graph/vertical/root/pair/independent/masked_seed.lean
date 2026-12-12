import graph.vertical.root.pair.masked.seed_count
import Mathlib.Basic.Finite.Sigma

/-! # Independent original-slot mask/root seed and full anchored replay

The computed mask is encoded by an unordered fixed-cardinality subset.
All remaining fields live over that chosen literal mask. Thus two raw
patterns with equal records have the same selected original row union,
and their actual mates agree throughout that full union. The numerical
witness is absent from the record. No second anchored closure is encoded.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedSeed
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges RootPairAngular QuotientAnchorLedger
variable {B : Type} [Fintype B]
noncomputable local instance independentEdgeFintype {X : Type} [Finite X]
    (T : Wick.Pairing (id : X→ X)) : Fintype (Edge T):=Fintype.ofFinite _

instance unionSeedFinite (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (L : Finset (GlobalSlots (productDegree τ k l)))
    (hT : ∀x,(matching τ k l G).val x∈L ↔ x∈L) (M c : ℕ) :
    Finite (UnionSeed τ k l G L hT M c):=by
  let : Fintype (Edge (angular τ k l G L hT)):=Fintype.ofFinite _
  let : Fintype (AnchoredNetwork.AnchoredRowSubset (roots τ k l L) M):=Fintype.ofFinite _
  let (H : AnchoredNetwork.AnchoredRowSubset (roots τ k l L) M) :
      Fintype (Seed τ k l G L hT H.val c):=by
    letI : Fintype (RowRestriction.Slots (angleRow τ k l G L hT) H.val):=Fintype.ofFinite _
    unfold Seed AnchoredSubset.Family AnchoredNetwork.AnchoredCubicFamily
    exact Fintype.ofFinite _
  exact Finite.of_fintype (UnionSeed τ k l G L hT M c)

abbrev Mask (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s : ℕ):=
  {L : Finset (GlobalSlots (productDegree τ k l))//
    (∀x,(matching τ k l G).val x∈L ↔ x∈L) ∧ L.card=s}

noncomputable local instance maskFintype (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s : ℕ) : Fintype (Mask τ k l G s):=Fintype.ofFinite _

abbrev IndependentSeed (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M c : ℕ):=
  ΣL : Mask τ k l G s,UnionSeed τ k l G L.val L.property.1 M c

noncomputable def maskSubsetCode (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s : ℕ) (L : Mask τ k l G s) :
    AnchoredNetwork.AnchoredRowSubset (∅ : Finset (GlobalSlots (productDegree τ k l))) s:=
  ⟨L.val,Finset.empty_subset _,by simpa only [Finset.card_empty,Nat.zero_add] using L.property.2⟩

 omit [Fintype B] in
 theorem maskSubsetCode_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s : ℕ) : Function.Injective (maskSubsetCode τ k l G s):=by
  intro L J he
  exact Subtype.ext (congrArg
    (fun C : AnchoredNetwork.AnchoredRowSubset (∅ : Finset (GlobalSlots (productDegree τ k l))) s => C.val) he)

 theorem mask_card_le_choose (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s : ℕ) :
    Nat.card (Mask τ k l G s)≤(Fintype.card (GlobalSlots (productDegree τ k l))).choose s:=by
  have h:=Nat.card_le_card_of_injective (maskSubsetCode τ k l G s) (maskSubsetCode_injective τ k l G s)
  have hB:=AnchoredNetwork.anchoredRowSubset_card_le (∅ : Finset (GlobalSlots (productDegree τ k l))) s
  simpa only [Finset.card_empty,Nat.sub_zero] using h.trans hB

noncomputable def selectedRows (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M c : ℕ) (C : IndependentSeed τ k l G s M c) :
    Finset (PhysicalRow τ l):=C.2.1.val

noncomputable def independentDecode (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M c : ℕ) (C : IndependentSeed τ k l G s M c)
    (z : GlobalSlots (productDegree τ k l)) : Option (GlobalSlots (productDegree τ k l)):=
  decode τ k l G C.1.val C.1.property.1 C.2.1.val c C.2.2 z

noncomputable def independentCode (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x) (s M c : ℕ)
    (hs : (actualMask τ k l G P).card=s)
    (hM : addedRows (imageSetoid (actualAngleMatching τ k l G P hn)
      (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))
      (roots τ k l (actualMask τ k l G P))=M)
    (hcount : Nat.card (Quotient (Setoid.comap (Subtype.val : roots τ k l (actualMask τ k l G P)→ PhysicalRow τ l)
      (imageSetoid (actualAngleMatching τ k l G P hn)
        (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))))=c) :
    IndependentSeed τ k l G s M c:=
  ⟨⟨actualMask τ k l G P,actual_mask_angular_closed τ k l G P,hs⟩,
    actualCode τ k l G P hn M c hM hcount⟩

 theorem independentCode_selectedRows (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x) (s M c : ℕ)
    (hs : (actualMask τ k l G P).card=s)
    (hM : addedRows (imageSetoid (actualAngleMatching τ k l G P hn)
      (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))
      (roots τ k l (actualMask τ k l G P))=M)
    (hcount : Nat.card (Quotient (Setoid.comap (Subtype.val : roots τ k l (actualMask τ k l G P)→ PhysicalRow τ l)
      (imageSetoid (actualAngleMatching τ k l G P hn)
        (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))))=c) :
    selectedRows τ k l G s M c (independentCode τ k l G P hn s M c hs hM hcount)=
      anchoredSupport (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
        (roots τ k l (actualMask τ k l G P)):=
  (actual_anchored_union_eq τ k l G P hn).symm

 theorem independentCode_decode (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x) (s M c : ℕ)
    (hs : (actualMask τ k l G P).card=s)
    (hM : addedRows (imageSetoid (actualAngleMatching τ k l G P hn)
      (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))
      (roots τ k l (actualMask τ k l G P))=M)
    (hcount : Nat.card (Quotient (Setoid.comap (Subtype.val : roots τ k l (actualMask τ k l G P)→ PhysicalRow τ l)
      (imageSetoid (actualAngleMatching τ k l G P hn)
        (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))))=c)
    (z : GlobalSlots (productDegree τ k l)) (hz : AnchoredSeed.slotRow τ k l z∈anchoredSupport
      (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)) (roots τ k l (actualMask τ k l G P))) :
    independentDecode τ k l G s M c (independentCode τ k l G P hn s M c hs hM hcount) z=some (P.val z):=
  actualCode_decode_full τ k l G P hn M c hM hcount z hz

 theorem independentCode_agreement_recovers (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P U : RawPairing τ k l)
    (hnP : ∀x,P.val x≠(matching τ k l G).val x) (hnU : ∀x,U.val x≠(matching τ k l G).val x)
    (s M c : ℕ) (hsP : (actualMask τ k l G P).card=s) (hsU : (actualMask τ k l G U).card=s)
    (hMP : addedRows (imageSetoid (actualAngleMatching τ k l G P hnP)
      (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))
      (roots τ k l (actualMask τ k l G P))=M)
    (hMU : addedRows (imageSetoid (actualAngleMatching τ k l G U hnU)
      (angleRow τ k l G (actualMask τ k l G U) (actual_mask_angular_closed τ k l G U)))
      (roots τ k l (actualMask τ k l G U))=M)
    (hcP : Nat.card (Quotient (Setoid.comap (Subtype.val : roots τ k l (actualMask τ k l G P)→ PhysicalRow τ l)
      (imageSetoid (actualAngleMatching τ k l G P hnP)
        (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P)))))=c)
    (hcU : Nat.card (Quotient (Setoid.comap (Subtype.val : roots τ k l (actualMask τ k l G U)→ PhysicalRow τ l)
      (imageSetoid (actualAngleMatching τ k l G U hnU)
        (angleRow τ k l G (actualMask τ k l G U) (actual_mask_angular_closed τ k l G U)))))=c)
    (he : independentCode τ k l G P hnP s M c hsP hMP hcP=
      independentCode τ k l G U hnU s M c hsU hMU hcU)
    (z : GlobalSlots (productDegree τ k l)) (hz : AnchoredSeed.slotRow τ k l z∈anchoredSupport
      (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)) (roots τ k l (actualMask τ k l G P))) :
    P.val z=U.val z:=by
  have hH:=congrArg (selectedRows τ k l G s M c) he
  rw [independentCode_selectedRows,independentCode_selectedRows] at hH
  have hzU : AnchoredSeed.slotRow τ k l z∈anchoredSupport
      (imageSetoid (rawSlotMatching τ k l U) (AnchoredSeed.slotRow τ k l)) (roots τ k l (actualMask τ k l G U)):=hH ▸ hz
  have hd:=congrArg (fun C : IndependentSeed τ k l G s M c=>independentDecode τ k l G s M c C z) he
  rw [independentCode_decode τ k l G P hnP s M c hsP hMP hcP z hz,
    independentCode_decode τ k l G U hnU s M c hsU hMU hcU z hzU] at hd
  exact Option.some.inj hd

 theorem mask_card_mul_factorial_le (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s : ℕ) :
    Nat.card (Mask τ k l G s)*s.factorial≤(Fintype.card (GlobalSlots (productDegree τ k l)))^s:=by
  have h:=Nat.card_le_card_of_injective (maskSubsetCode τ k l G s) (maskSubsetCode_injective τ k l G s)
  have hB:=AnchoredNetwork.anchoredRowSubset_card_mul_factorial_le (∅ : Finset (GlobalSlots (productDegree τ k l))) s
  exact (Nat.mul_le_mul_right _ h).trans (by simpa only [Finset.card_empty,Nat.sub_zero] using hB)

 theorem independentSeed_card_mul_factorial_le (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (hB : 0< Fintype.card B) (s M c : ℕ) :
    Nat.card (IndependentSeed τ k l G s M c)*M.factorial≤
      ∑L : Mask τ k l G s,
        (Fintype.card (PhysicalRow τ l)-(roots τ k l L.val).card)^M*
          AnchoredSubset.alphabet (angleRow τ k l G L.val L.property.1) (roots τ k l L.val) M c *
          Nat.card (GlobalSlots (productDegree τ k l))^s:=by
  rw [Nat.card_sigma,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro L hL
  have hr : Fintype.card B≤(roots τ k l L.val).card:=by
    rw [←AnchoredSeed.roots_card τ l]
    exact Finset.card_le_card (Finset.subset_union_left : AnchoredSeed.roots τ l⊆roots τ k l L.val)
  have hc:=unionSeed_card_mul_factorial_le τ k l G L.val L.property.1 (by omega) M c
  simpa only [L.property.2] using hc

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedSeed
