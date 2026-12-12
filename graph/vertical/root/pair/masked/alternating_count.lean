import graph.vertical.root.pair.independent.masked_seed
import graph.vertical.root.pair.geometry.join_slack
import graph.alternating.matching_sharp_profile_count

/-!
# Alternating count

This module collects the following parts, each in its own section:

- `kappa_profile`: The fixed-mask FULL anchored-continuation fiber
- `alternating_data`: The recorded full original row union initializes the genuine exploration
- `alternating_count`: The actual joint root seed and alternating original-matching fiber
-/

/-! ## `kappa_profile` -/

section

/-! # The fixed-mask FULL anchored-continuation fiber

The exact original continuation ledger computes the full root component
count. Only its actual small/full loss, at most half the removed slots,
is encoded. Thus component choices have exception width and contribute
one choice when the mask is empty. The unordered H factorial remains
in the literal finite carrier count.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedSeed
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges RootPairAngular QuotientAnchorLedger
variable {B : Type} [Fintype B]
noncomputable local instance profileEdgeFintype {X : Type} [Finite X]
    (T : Wick.Pairing (id : X→ X)) : Fintype (Edge T):=Fintype.ofFinite _

abbrev ProfileMask (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ):=
  {L : Mask τ k l G s//κ≤(roots τ k l L.val).card+M ∧ Even ((roots τ k l L.val).card+M-κ)}

noncomputable local instance profileMaskFintype (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) : Fintype (ProfileMask τ k l G s M κ):=Fintype.ofFinite _

noncomputable def fullComponents (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (L : ProfileMask τ k l G s M κ) : ℕ:=
  ((roots τ k l L.val.val).card+M-κ)/2

 theorem profileMask_identity (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (L : ProfileMask τ k l G s M κ) :
    κ+2*fullComponents τ k l G s M κ L=(roots τ k l L.val.val).card+M:=by
  obtain ⟨a,ha⟩:=L.property.2
  have hle:=L.property.1
  dsimp only [fullComponents]
  omega

abbrev KappaSeed (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ):=
  ΣL : ProfileMask τ k l G s M κ,Σj : Fin (s/2+1),
    UnionSeed τ k l G L.val.val L.val.property.1 M (fullComponents τ k l G s M κ L+j.val)

noncomputable def kappaAlphabet {X R : Type} [Fintype X] [Fintype R]
    (f : X→ R) (C : Finset R) (M κ : ℕ) : ℕ:=
  let K:=C.card
  let e:=AnchoredSubset.noncubicCount f C
  ((e+1)*(512^(K+e)*(K+e)^(K/2+κ-M+4*e)))*(4*K+2*M)^M*2^(4*K+2*M)

 theorem alphabet_le_kappa {X R : Type} [Fintype X] [Fintype R]
    (f : X→ R) (C : Finset R) (M κ c cs : ℕ) (hC : 0< C.card)
    (hκ : κ+2*c=C.card+M) (hcs : c≤ cs) :
    AnchoredSubset.alphabet f C M cs≤ kappaAlphabet f C M κ:=by
  have he:=alphabet_exponent_le hκ hcs (e:=AnchoredSubset.noncubicCount f C)
  have hp : 0< C.card+AnchoredSubset.noncubicCount f C:=by omega
  dsimp only [AnchoredSubset.alphabet,kappaAlphabet]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right hp he

noncomputable def kappaSelectedRows (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (C : KappaSeed τ k l G s M κ) :
    Finset (PhysicalRow τ l):=C.2.2.1.val

noncomputable def kappaDecode (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (C : KappaSeed τ k l G s M κ)
    (z : GlobalSlots (productDegree τ k l)) : Option (GlobalSlots (productDegree τ k l)):=
  decode τ k l G C.1.val.val C.1.val.property.1 C.2.2.1.val
    (fullComponents τ k l G s M κ C.1+C.2.1.val) C.2.2.2 z

noncomputable def kappaCode (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x)
    (hrows : ∀C : Quotient (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)),
      2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)) C).card)
    (s M κ : ℕ) (hs : (actualMask τ k l G P).card=s)
    (hM : addedRows (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (roots τ k l (actualMask τ k l G P))=M)
    (hκ : anchoredContinuationCost (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (roots τ k l (actualMask τ k l G P))=κ) : KappaSeed τ k l G s M κ:=by
  let L:=actualMask τ k l G P
  let S:=imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)
  let A:=imageSetoid (actualAngleMatching τ k l G P hn)
    (angleRow τ k l G L (actual_mask_angular_closed τ k l G P))
  let C:=roots τ k l L
  let cf:=Nat.card (Quotient (Setoid.comap (Subtype.val : C→ PhysicalRow τ l) S))
  let cs:=Nat.card (Quotient (Setoid.comap (Subtype.val : C→ PhysicalRow τ l) A))
  have hi : κ+2*cf=C.card+M:=by
    have h:=full_anchored_class_identity τ k l G P hrows
    dsimp only at h
    rw [hM,hκ] at h
    exact h
  have hle : κ≤ C.card+M:=by omega
  have hev : Even (C.card+M-κ):=⟨cf,by omega⟩
  let LM : ProfileMask τ k l G s M κ:=⟨⟨L,actual_mask_angular_closed τ k l G P,hs⟩,hle,hev⟩
  have hf : fullComponents τ k l G s M κ LM=cf:=by
    change (C.card+M-κ)/2=cf
    omega
  have hinterval:=actual_root_component_interval τ k l G P hn
  change cf≤ cs ∧ cs≤ cf+L.card/2 at hinterval
  have hj : cs-cf< s/2+1:=by dsimp only [L] at hinterval;rw [hs] at hinterval;omega
  let j : Fin (s/2+1):=⟨cs-cf,hj⟩
  have hcs : cs=fullComponents τ k l G s M κ LM+j.val:=by dsimp only [j];omega
  have hm : addedRows A C=M:=(actual_addedRows_eq τ k l G P hn).trans hM
  exact ⟨LM,j,actualCode τ k l G P hn M _ hm hcs⟩

 theorem kappaCode_selectedRows (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x)
    (hrows : ∀C : Quotient (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)),
      2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)) C).card)
    (s M κ : ℕ) (hs : (actualMask τ k l G P).card=s)
    (hM : addedRows (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (roots τ k l (actualMask τ k l G P))=M)
    (hκ : anchoredContinuationCost (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (roots τ k l (actualMask τ k l G P))=κ) :
    kappaSelectedRows τ k l G s M κ (kappaCode τ k l G P hn hrows s M κ hs hM hκ)=
      anchoredSupport (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
        (roots τ k l (actualMask τ k l G P)):=
  (actual_anchored_union_eq τ k l G P hn).symm

 theorem kappaCode_decode (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀x,P.val x≠(matching τ k l G).val x)
    (hrows : ∀C : Quotient (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)),
      2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)) C).card)
    (s M κ : ℕ) (hs : (actualMask τ k l G P).card=s)
    (hM : addedRows (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (roots τ k l (actualMask τ k l G P))=M)
    (hκ : anchoredContinuationCost (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (roots τ k l (actualMask τ k l G P))=κ)
    (z : GlobalSlots (productDegree τ k l)) (hz : AnchoredSeed.slotRow τ k l z∈anchoredSupport
      (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)) (roots τ k l (actualMask τ k l G P))) :
    kappaDecode τ k l G s M κ (kappaCode τ k l G P hn hrows s M κ hs hM hκ) z=some (P.val z):=by
  let S:=imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)
  let A:=imageSetoid (actualAngleMatching τ k l G P hn)
    (angleRow τ k l G (actualMask τ k l G P) (actual_mask_angular_closed τ k l G P))
  let C0:=roots τ k l (actualMask τ k l G P)
  let cf:=Nat.card (Quotient (Setoid.comap (Subtype.val : C0→ PhysicalRow τ l) S))
  let cs:=Nat.card (Quotient (Setoid.comap (Subtype.val : C0→ PhysicalRow τ l) A))
  have hi : κ+2*cf=C0.card+M:=by
    have h:=full_anchored_class_identity τ k l G P hrows
    dsimp only at h
    rw [hM,hκ] at h
    exact h
  have hcs : cf≤ cs:=(actual_root_component_interval τ k l G P hn).1
  have hc : cs=(C0.card+M-κ)/2+(cs-cf):=by omega
  have hm :=(actual_addedRows_eq τ k l G P hn).trans hM
  unfold kappaDecode kappaCode
  exact actualCode_decode_full τ k l G P hn M ((C0.card+M-κ)/2+(cs-cf)) hm hc z hz

 theorem kappaSeed_card_mul_factorial_le (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (hB : 0< Fintype.card B) (s M κ : ℕ) :
    Nat.card (KappaSeed τ k l G s M κ)*M.factorial≤
      ∑L : ProfileMask τ k l G s M κ,
        (s/2+1)*((Fintype.card (PhysicalRow τ l)-(roots τ k l L.val.val).card)^M*
          kappaAlphabet (angleRow τ k l G L.val.val L.val.property.1) (roots τ k l L.val.val) M κ *
          Nat.card (GlobalSlots (productDegree τ k l))^s):=by
  rw [Nat.card_sigma,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro L hL
  rw [Nat.card_sigma,Finset.sum_mul]
  have hroot : 0<(roots τ k l L.val.val).card:=by
    have hr : Fintype.card B≤(roots τ k l L.val.val).card:=by
      rw [←AnchoredSeed.roots_card τ l]
      exact Finset.card_le_card (Finset.subset_union_left : AnchoredSeed.roots τ l⊆roots τ k l L.val.val)
    omega
  calc
    _≤∑_j : Fin (s/2+1),
        (Fintype.card (PhysicalRow τ l)-(roots τ k l L.val.val).card)^M*
          kappaAlphabet (angleRow τ k l G L.val.val L.val.property.1) (roots τ k l L.val.val) M κ *
          Nat.card (GlobalSlots (productDegree τ k l))^s:=by
      apply Finset.sum_le_sum
      intro j hj
      have hc:=unionSeed_card_mul_factorial_le τ k l G L.val.val L.val.property.1 hroot M
        (fullComponents τ k l G s M κ L+j.val)
      have ha:=alphabet_le_kappa (angleRow τ k l G L.val.val L.val.property.1) (roots τ k l L.val.val)
        M κ (fullComponents τ k l G s M κ L) (fullComponents τ k l G s M κ L+j.val)
        hroot (profileMask_identity τ k l G s M κ L) (by omega)
      have hpow := (congrArg (fun n : ℕ => Nat.card (GlobalSlots (productDegree τ k l))^n)
        L.val.property.2).le
      exact hc.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hpow)
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedSeed

end

/-! ## `alternating_data` -/

section

/-! # The recorded full original row union initializes the genuine exploration

The quartic charts use the full SourceGeometry angular matching, including
introduced stems. A recorded full anchored union is already mate closed and
row saturated, so the original closure word is literally empty. All later
queues therefore retain t=0; no second anchored address alphabet is added.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical
variable {X R : Type} [Fintype X] [Fintype R]

 theorem mem_anchors_iff (D : Data X R) (z : X) :
    z∈anchors D ↔ D.row z∈D.badRows:=by
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ z))

 theorem anchors_noRowFrontier (D : Data X R) : ¬HasRowFrontier D (anchors D):=by
  rintro ⟨x,hx,y,hy,hxy⟩
  exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxy ▸ (Finset.mem_filter.mp hx).2⟩)

 theorem initial_eq_anchors_of_closed (D : Data X R) (P : Wick.Pairing (id : X→ X))
    (hP : MateClosed P (anchors D)) : initial P (anchors D)=anchors D:=by
  unfold initial
  apply Finset.union_eq_left.mpr
  intro x hx
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
  exact hP y hy

 theorem WholeComponent.anchoredState_eq_of_anchorClosed (D : Data X R)
    (P : Wick.Pairing (id : X→ X)) (hP : MateClosed P (anchors D)) :
    WholeComponent.anchoredState D P=(anchors D,[]):=by
  have hi:=initial_eq_anchors_of_closed D P hP
  have hn : ¬HasRowFrontier D (initial P (anchors D)):=by
    simpa only [hi] using anchors_noRowFrontier D
  unfold WholeComponent.anchoredState
  cases hX : Fintype.card X with
  | zero=>simpa only [hX,closeRows] using congrArg (fun K : Finset X=>(K,([] : List X))) hi
  | succ n=>simpa only [hX,closeRows,dite_eq_right hn] using congrArg (fun K : Finset X=>(K,([] : List X))) hi

end EllipsoidFitting.Graph.MatchingEdges.AlternatingSlots.Canonical

namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedAlternating
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges RootPairAngular QuotientAnchorLedger
open AlternatingSlots AlternatingSlots.Canonical
variable {N : ℕ}
noncomputable local instance dataEdgeFintype {X : Type} [Finite X]
    (T : Wick.Pairing (id : X→ X)) : Fintype (Edge T):=Fintype.ofFinite _

noncomputable def quarticAngles (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (H : Finset (PhysicalRow τ l))
    (hH : AnchoredSeed.roots τ l⊆H) (r : PhysicalRow τ l) (hr : r∉H) :
    Fin 2≃{e : Edge (matching τ k l G)//AngularQuotient.row (matching τ k l G) (AnchoredSeed.slotRow τ k l) e=r}:=by
  let A:={e : Edge (matching τ k l G)//AngularQuotient.row (matching τ k l G) (AnchoredSeed.slotRow τ k l) e=r}
  have h4:=AnchoredSeed.nonroot_slot_card τ k l G r (fun h=>hr (hH h))
  have ha : Nat.card A=2:=by
    have h:=AngularQuotient.rowSlot_card (matching τ k l G) (AnchoredSeed.slotRow τ k l)
      (matching_row τ k l G) r
    change Nat.card {z : GlobalSlots (productDegree τ k l)//AnchoredSeed.slotRow τ k l z=r}=2*Nat.card A at h
    omega
  have hf : Fintype.card A=2:=by rw [←Nat.card_eq_fintype_card];exact ha
  exact ((Fintype.equivFin A).trans (finCongr hf)).symm

noncomputable def quarticChart (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (H : Finset (PhysicalRow τ l))
    (hH : AnchoredSeed.roots τ l⊆H) (r : PhysicalRow τ l) (hr : r∉H) :
    QuarticRowPort≃{z : GlobalSlots (productDegree τ k l)//AnchoredSeed.slotRow τ k l z=r}:=
  (Equiv.prodCongr (quarticAngles τ k l G H hH r hr) (Equiv.refl (Fin 2))).trans
    (AngularQuotient.rowSlotEquiv (matching τ k l G) (AnchoredSeed.slotRow τ k l) (matching_row τ k l G) r).symm

 theorem quarticChart_flip (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (H : Finset (PhysicalRow τ l))
    (hH : AnchoredSeed.roots τ l⊆H) (r : PhysicalRow τ l) (hr : r∉H) (p : QuarticRowPort) :
    (quarticChart τ k l G H hH r hr (quarticRowPortFlip p)).val=
      (matching τ k l G).val (quarticChart τ k l G H hH r hr p).val:=by
  rcases p with ⟨a,u⟩
  fin_cases u
  · change endpoint (matching τ k l G) ((quarticAngles τ k l G H hH r hr) a).val 1=
      (matching τ k l G).val (endpoint (matching τ k l G) ((quarticAngles τ k l G H hH r hr) a).val 0)
    rfl
  · change endpoint0 (matching τ k l G) ((quarticAngles τ k l G H hH r hr) a).val=
      (matching τ k l G).val ((matching τ k l G).val (endpoint0 (matching τ k l G)
        ((quarticAngles τ k l G H hH r hr) a).val))
    exact ((matching τ k l G).property.1 _).symm

noncomputable def data (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (H : Finset (PhysicalRow τ l)) (hH : AnchoredSeed.roots τ l⊆H) :
    Canonical.Data (GlobalSlots (productDegree τ k l)) (PhysicalRow τ l) where
  row:=AnchoredSeed.slotRow τ k l
  angular:=matching τ k l G
  circle:=circleMatching τ k l G
  badRows:=H
  chart:=quarticChart τ k l G H hH
  chart_flip:=quarticChart_flip τ k l G H hH

 theorem data_covered (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (H : Finset (PhysicalRow τ l)) (hH : AnchoredSeed.roots τ l⊆H)
    (hN : 0< N) : Covered (data τ k l G H hH):=by
  intro y
  obtain ⟨a,ha,hay⟩:=originalRootEntries_cover τ k l G hN y
  refine ⟨a,?_,hay⟩
  obtain ⟨b,hb⟩:=(Finset.mem_filter.mp ha).2
  have hroot : AnchoredSeed.slotRow τ k l a∈H:=
    hH ((AnchoredSeed.mem_roots τ l _).mpr ⟨b,hb.symm⟩)
  exact (mem_anchors_iff (data τ k l G H hH) a).mpr hroot

 theorem data_valid (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀z,P.val z≠(matching τ k l G).val z)
    (H : Finset (PhysicalRow τ l)) (hH : AnchoredSeed.roots τ l⊆H)
    (hL : MaskedSeed.touchedRows τ k l (MaskedSeed.actualMask τ k l G P)⊆H) :
    Valid (data τ k l G H hH) (rawSlotMatching τ k l P):=by
  intro z hz
  have hzL : z∉MaskedSeed.actualMask τ k l G P:=by
    intro hzL
    have ht : AnchoredSeed.slotRow τ k l z∈MaskedSeed.touchedRows τ k l (MaskedSeed.actualMask τ k l G P):=by
      simp only [MaskedSeed.touchedRows,Finset.mem_image]
      exact ⟨z,hzL,rfl⟩
    exact hz (hL ht)
  exact pairMatchings_commute_of_not_mem_largePairSlots (rawSlotMatching τ k l P) (matching τ k l G) hn z hzL

 theorem data_supported (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (H : Finset (PhysicalRow τ l)) (hH : AnchoredSeed.roots τ l⊆H)
    (hrows : ∀C : Quotient (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)),
      2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)) C).card) :
    WholeComponent.Supported (data τ k l G H hH) (rawSlotMatching τ k l P):=by
  intro r
  exact hrows (Quotient.mk _ r)

 theorem data_anchors_closed (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (H : Finset (PhysicalRow τ l)) (hH : AnchoredSeed.roots τ l⊆H)
    (he : H=anchoredSupport (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P))) :
    MateClosed (rawSlotMatching τ k l P) (anchors (data τ k l G H hH)):=by
  intro z hz
  have hzH : AnchoredSeed.slotRow τ k l z∈H:=by
    exact (mem_anchors_iff (data τ k l G H hH) z).mp hz
  have hrow : AnchoredSeed.slotRow τ k l z∈anchoredSupport
      (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P)):=he ▸ hzH
  have hm:=RowRestriction.anchoredSupport_closed (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)
    (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P)) z hrow
  have hmH : AnchoredSeed.slotRow τ k l ((rawSlotMatching τ k l P).val z)∈H:=he.symm ▸ hm
  exact (mem_anchors_iff (data τ k l G H hH) ((rawSlotMatching τ k l P).val z)).mpr hmH

 theorem original_roots_subset_masked (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (L : Finset (GlobalSlots (productDegree τ k l))) : AnchoredSeed.roots τ l⊆MaskedSeed.roots τ k l L:=by
  intro r hr
  simpa only [MaskedSeed.roots,Finset.mem_union] using
    (Or.inl hr : r∈AnchoredSeed.roots τ l ∨ r∈MaskedSeed.touchedRows τ k l L)

noncomputable def codeData (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (C : MaskedSeed.KappaSeed τ k l G s M κ) :
    Canonical.Data (GlobalSlots (productDegree τ k l)) (PhysicalRow τ l):=
  data τ k l G (MaskedSeed.kappaSelectedRows τ k l G s M κ C)
    ((original_roots_subset_masked τ k l C.1.val.val).trans C.2.2.1.property.1)

 theorem codeData_covered (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (C : MaskedSeed.KappaSeed τ k l G s M κ) (hN : 0< N) :
    Covered (codeData τ k l G s M κ C):=data_covered τ k l G _ _ hN

 theorem actualCode_valid (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀z,P.val z≠(matching τ k l G).val z)
    (hrows : ∀C : Quotient (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)),
      2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)) C).card)
    (s M κ : ℕ) (hs : (MaskedSeed.actualMask τ k l G P).card=s)
    (hM : addedRows (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P))=M)
    (hκ : anchoredContinuationCost (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P))=κ) :
    Valid (codeData τ k l G s M κ (MaskedSeed.kappaCode τ k l G P hn hrows s M κ hs hM hκ)) (rawSlotMatching τ k l P):=by
  apply data_valid τ k l G P hn _ _
  intro r hr
  have hH:=MaskedSeed.kappaCode_selectedRows τ k l G P hn hrows s M κ hs hM hκ
  have hr0 : r∈MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P):=by
    simpa only [MaskedSeed.roots,Finset.mem_union] using
      (Or.inr hr : r∈AnchoredSeed.roots τ l ∨ r∈MaskedSeed.touchedRows τ k l (MaskedSeed.actualMask τ k l G P))
  have hm:=roots_subset_anchoredSupport
    (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
    (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P)) hr0
  exact hH.symm ▸ hm

 theorem actualCode_supported (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀z,P.val z≠(matching τ k l G).val z)
    (hrows : ∀C : Quotient (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)),
      2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)) C).card)
    (s M κ : ℕ) (hs : (MaskedSeed.actualMask τ k l G P).card=s)
    (hM : addedRows (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P))=M)
    (hκ : anchoredContinuationCost (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P))=κ) :
    WholeComponent.Supported (codeData τ k l G s M κ (MaskedSeed.kappaCode τ k l G P hn hrows s M κ hs hM hκ)) (rawSlotMatching τ k l P):=
  data_supported τ k l G P _ _ hrows

 theorem actualCode_anchors_closed (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀z,P.val z≠(matching τ k l G).val z)
    (hrows : ∀C : Quotient (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)),
      2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)) C).card)
    (s M κ : ℕ) (hs : (MaskedSeed.actualMask τ k l G P).card=s)
    (hM : addedRows (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P))=M)
    (hκ : anchoredContinuationCost (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P))=κ) :
    MateClosed (rawSlotMatching τ k l P) (anchors (codeData τ k l G s M κ (MaskedSeed.kappaCode τ k l G P hn hrows s M κ hs hM hκ))):=
  data_anchors_closed τ k l G P _ _ (MaskedSeed.kappaCode_selectedRows τ k l G P hn hrows s M κ hs hM hκ)

 theorem actualCode_anchoredState (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀z,P.val z≠(matching τ k l G).val z)
    (hrows : ∀C : Quotient (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)),
      2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l)) C).card)
    (s M κ : ℕ) (hs : (MaskedSeed.actualMask τ k l G P).card=s)
    (hM : addedRows (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P))=M)
    (hκ : anchoredContinuationCost (imageSetoid (rawSlotMatching τ k l P) (AnchoredSeed.slotRow τ k l))
      (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P))=κ) :
    WholeComponent.anchoredState (codeData τ k l G s M κ (MaskedSeed.kappaCode τ k l G P hn hrows s M κ hs hM hκ)) (rawSlotMatching τ k l P)=
      (anchors (codeData τ k l G s M κ (MaskedSeed.kappaCode τ k l G P hn hrows s M κ hs hM hκ)),[]):=
  WholeComponent.anchoredState_eq_of_anchorClosed _ _ (actualCode_anchors_closed τ k l G P hn hrows s M κ hs hM hκ)

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedAlternating

end

/-! ## `alternating_count` -/

section

/-! # The actual joint root seed and alternating original-matching fiber

Each original pattern has one computed fixed-mask/full-kappa seed. Over that
literal seed the sharp queues recover the unchanged original involution.
The full anchored domain has no closure word, so the address exponent is a,
not a+t. Both the unordered selected-row factorial M! and the single queue
factorial a! remain in the final finite bound. No numerical labels or signed
run-length cancellation are replaced by this matching count.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedAlternating.Profile
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges RootPairAngular QuotientAnchorLedger
open AlternatingSlots AlternatingSlots.Canonical AlternatingSlots.Canonical.WholeComponent
variable {N : ℕ}
noncomputable local instance countEdgeFintype {X : Type} [Finite X]
    (T : Wick.Pairing (id : X→ X)) : Fintype (Edge T):=Fintype.ofFinite _

structure Pattern (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) where
  raw : RawPairing τ k l
  noCommon : ∀z,raw.val z≠(matching τ k l G).val z
  rows : ∀C : Quotient (imageSetoid (rawSlotMatching τ k l raw) (AnchoredSeed.slotRow τ k l)),
    2≤(quotientPhysicalSupport (imageSetoid (rawSlotMatching τ k l raw) (AnchoredSeed.slotRow τ k l)) C).card
  maskCard : (MaskedSeed.actualMask τ k l G raw).card=s
  added : addedRows (imageSetoid (rawSlotMatching τ k l raw) (AnchoredSeed.slotRow τ k l))
    (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G raw))=M
  continuation : anchoredContinuationCost (imageSetoid (rawSlotMatching τ k l raw) (AnchoredSeed.slotRow τ k l))
    (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G raw))=κ

 theorem Pattern.raw_injective (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) :
    Function.Injective (Pattern.raw : Pattern τ k l G s M κ→ RawPairing τ k l):=by
  intro P U he
  cases P
  cases U
  cases he
  rfl

instance patternFinite (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) : Finite (Pattern τ k l G s M κ):=
  Finite.of_injective _ (Pattern.raw_injective τ k l G s M κ)

noncomputable local instance countProfileMaskFintype (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) : Fintype (MaskedSeed.ProfileMask τ k l G s M κ):=Fintype.ofFinite _
noncomputable local instance countKappaSeedFintype (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) : Fintype (MaskedSeed.KappaSeed τ k l G s M κ):=Fintype.ofFinite _

noncomputable def code (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (P : Pattern τ k l G s M κ) :
    MaskedSeed.KappaSeed τ k l G s M κ:=
  MaskedSeed.kappaCode τ k l G P.raw P.noCommon P.rows s M κ P.maskCard P.added P.continuation

noncomputable def datum (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (C : MaskedSeed.KappaSeed τ k l G s M κ):=
  codeData τ k l G s M κ C

noncomputable def covered (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (C : MaskedSeed.KappaSeed τ k l G s M κ) (hN : 0< N) :
    Covered (datum τ k l G s M κ C):=codeData_covered τ k l G s M κ C hN

abbrev Fiber (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (C : MaskedSeed.KappaSeed τ k l G s M κ)
    (hN : 0< N) (r c a : ℕ):=
  {P : Pattern τ k l G s M κ//code τ k l G s M κ P=C ∧
    SharpProfile (datum τ k l G s M κ C) (covered τ k l G s M κ C hN)
      (rawSlotMatching τ k l P.raw) 0 r c a}

noncomputable def asSharp (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (C : MaskedSeed.KappaSeed τ k l G s M κ)
    (hN : 0< N) (r c a : ℕ) (P : Fiber τ k l G s M κ C hN r c a) :
    SharpFamily (datum τ k l G s M κ C) (covered τ k l G s M κ C hN) 0 r c a:=by
  have hv:=actualCode_valid τ k l G P.val.raw P.val.noCommon P.val.rows s M κ
    P.val.maskCard P.val.added P.val.continuation
  have hs:=actualCode_supported τ k l G P.val.raw P.val.noCommon P.val.rows s M κ
    P.val.maskCard P.val.added P.val.continuation
  change Valid (datum τ k l G s M κ (code τ k l G s M κ P.val)) (rawSlotMatching τ k l P.val.raw) at hv
  change Supported (datum τ k l G s M κ (code τ k l G s M κ P.val)) (rawSlotMatching τ k l P.val.raw) at hs
  have hvC:=congrArg (fun J : MaskedSeed.KappaSeed τ k l G s M κ=>
    Valid (datum τ k l G s M κ J) (rawSlotMatching τ k l P.val.raw)) P.property.1
  have hsC:=congrArg (fun J : MaskedSeed.KappaSeed τ k l G s M κ=>
    Supported (datum τ k l G s M κ J) (rawSlotMatching τ k l P.val.raw)) P.property.1
  exact ⟨rawSlotMatching τ k l P.val.raw,hvC.mp hv,P.val.noCommon,hsC.mp hs,P.property.2⟩

 theorem fiber_decode (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (C : MaskedSeed.KappaSeed τ k l G s M κ)
    (hN : 0< N) (r c a : ℕ) (P : Fiber τ k l G s M κ C hN r c a)
    (z : GlobalSlots (productDegree τ k l)) (hz : z∈anchors (datum τ k l G s M κ C)) :
    MaskedSeed.kappaDecode τ k l G s M κ C z=some (P.val.raw.val z):=by
  have hC:=congrArg (MaskedSeed.kappaSelectedRows τ k l G s M κ) P.property.1
  have hH : MaskedSeed.kappaSelectedRows τ k l G s M κ C=
      anchoredSupport (imageSetoid (rawSlotMatching τ k l P.val.raw) (AnchoredSeed.slotRow τ k l))
        (MaskedSeed.roots τ k l (MaskedSeed.actualMask τ k l G P.val.raw)):=
    hC.symm.trans (MaskedSeed.kappaCode_selectedRows τ k l G P.val.raw P.val.noCommon P.val.rows s M κ
      P.val.maskCard P.val.added P.val.continuation)
  have hzH : AnchoredSeed.slotRow τ k l z∈MaskedSeed.kappaSelectedRows τ k l G s M κ C:=by
    exact (mem_anchors_iff (datum τ k l G s M κ C) z).mp hz
  have hzP:=hH ▸ hzH
  have hd:=MaskedSeed.kappaCode_decode τ k l G P.val.raw P.val.noCommon P.val.rows s M κ
    P.val.maskCard P.val.added P.val.continuation z hzP
  change MaskedSeed.kappaDecode τ k l G s M κ (code τ k l G s M κ P.val) z=some (P.val.raw.val z) at hd
  have hdC:=congrArg (fun J : MaskedSeed.KappaSeed τ k l G s M κ=>
    MaskedSeed.kappaDecode τ k l G s M κ J z) P.property.1
  exact hdC.symm.trans hd

noncomputable def fiberRecord (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (C : MaskedSeed.KappaSeed τ k l G s M κ)
    (hN : 0< N) (r c a : ℕ) (P : Fiber τ k l G s M κ C hN r c a) :
    SharpRecord (GlobalSlots (productDegree τ k l)) 0 r c a:=
  sharpRecord (datum τ k l G s M κ C) (covered τ k l G s M κ C hN) 0 r c a (asSharp τ k l G s M κ C hN r c a P)

 theorem fiberRecord_injective (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (C : MaskedSeed.KappaSeed τ k l G s M κ)
    (hN : 0< N) (r c a : ℕ) : Function.Injective (fiberRecord τ k l G s M κ C hN r c a):=by
  intro P U he
  let D:=datum τ k l G s M κ C
  let hD:=covered τ k l G s M κ C hN
  let p:=rawSlotMatching τ k l P.val.raw
  let u:=rawSlotMatching τ k l U.val.raw
  have hanchor : ∀x∈anchors D,p.val x=u.val x:=by
    intro x hx
    exact Option.some.inj ((fiber_decode τ k l G s M κ C hN r c a P x hx).symm.trans
      (fiber_decode τ k l G s M κ C hN r c a U x hx))
  have hw : (anchoredState D p).2=(anchoredState D u).2:=
    congrArg (fun R : SharpRecord (GlobalSlots (productDegree τ k l)) 0 r c a=>R.1.val) he
  have hl : profileLengths D hD p=profileLengths D hD u:=
    congrArg (fun R : SharpRecord (GlobalSlots (productDegree τ k l)) 0 r c a=>R.2.1.val) he
  have hb : profileBits D hD p=profileBits D hD u:=
    congrArg (fun R : SharpRecord (GlobalSlots (productDegree τ k l)) 0 r c a=>R.2.2.1.val) he
  have ht : profileTargets D hD p=profileTargets D hD u:=
    congrArg (fun R : SharpRecord (GlobalSlots (productDegree τ k l)) 0 r c a=>R.2.2.2.val) he
  have hr : (rowControls (wholeRun D hD p)).length=(rowControls (wholeRun D hD u)).length:=
    P.property.2.2.1.trans U.property.2.2.1.symm
  have hm:=wholeRun_injective D hD p u (asSharp τ k l G s M κ C hN r c a P).property.1
    (asSharp τ k l G s M κ C hN r c a U).property.1 P.val.noCommon U.val.noCommon
    (asSharp τ k l G s M κ C hN r c a P).property.2.2.1
    (asSharp τ k l G s M κ C hN r c a U).property.2.2.1 hanchor hw
    (wholeRun_record_ext D hD p u hr hl hb ht)
  apply Subtype.ext
  apply Pattern.raw_injective τ k l G s M κ
  apply Wick.Pairing.ext
  intro z
  exact congrArg (fun Q : Wick.Pairing (id : GlobalSlots (productDegree τ k l)→ GlobalSlots (productDegree τ k l))=>Q.val z) hm

 theorem fiber_card_le (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (C : MaskedSeed.KappaSeed τ k l G s M κ)
    (hN : 0< N) (r c a : ℕ) :
    Nat.card (Fiber τ k l G s M κ C hN r c a)≤
      Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*(r+c+a-1).choose a:=by
  have hi:=Nat.card_le_card_of_injective (fiberRecord τ k l G s M κ C hN r c a)
    (fiberRecord_injective τ k l G s M κ C hN r c a)
  exact hi.trans (by simpa only [Nat.zero_add] using sharpRecord_card_le (X:=GlobalSlots (productDegree τ k l)) 0 r c a)

abbrev Family (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (hN : 0< N) (r c a : ℕ):=
  ΣC : MaskedSeed.KappaSeed τ k l G s M κ,Fiber τ k l G s M κ C hN r c a

 theorem family_card_le (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (hN : 0< N) (r c a : ℕ) :
    Nat.card (Family τ k l G s M κ hN r c a)≤
      Nat.card (MaskedSeed.KappaSeed τ k l G s M κ)*Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*(r+c+a-1).choose a:=by
  rw [Nat.card_sigma]
  calc
    _≤∑_C : MaskedSeed.KappaSeed τ k l G s M κ,
        Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*(r+c+a-1).choose a:=by
      apply Finset.sum_le_sum
      intro C hC
      exact fiber_card_le τ k l G s M κ C hN r c a
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id,Nat.mul_assoc]

noncomputable def seedBudget (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) : ℕ:=
  ∑L : MaskedSeed.ProfileMask τ k l G s M κ,
    (s/2+1)*((Fintype.card (PhysicalRow τ l)-(MaskedSeed.roots τ k l L.val.val).card)^M*
      MaskedSeed.kappaAlphabet (MaskedSeed.angleRow τ k l G L.val.val L.val.property.1)
        (MaskedSeed.roots τ k l L.val.val) M κ*Nat.card (GlobalSlots (productDegree τ k l))^s)

 theorem family_card_mul_factorials_le (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (hN : 0< N) (r c a : ℕ) :
    Nat.card (Family τ k l G s M κ hN r c a)*M.factorial*a.factorial≤
      seedBudget τ k l G s M κ*Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*(r+c+a)^a:=by
  have hc:=Nat.mul_le_mul_right a.factorial (family_card_le τ k l G s M κ hN r c a)
  have hs : Nat.card (MaskedSeed.KappaSeed τ k l G s M κ)*M.factorial≤ seedBudget τ k l G s M κ:=
    MaskedSeed.kappaSeed_card_mul_factorial_le τ k l G (by simpa only [Fintype.card_fin] using hN) s M κ
  have hp : Nat.card (Family τ k l G s M κ hN r c a)*a.factorial≤
      Nat.card (MaskedSeed.KappaSeed τ k l G s M κ)*Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*(r+c+a)^a:=by
    calc
      _≤(Nat.card (MaskedSeed.KappaSeed τ k l G s M κ)*Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*(r+c+a-1).choose a)*a.factorial:=hc
      _=(Nat.card (MaskedSeed.KappaSeed τ k l G s M κ)*Nat.card (GlobalSlots (productDegree τ k l))^a*2^r)*
          ((r+c+a-1).choose a*a.factorial):=by ring
      _≤_:=Nat.mul_le_mul_left _ (lengthProfile_choose_factorial_le (r+c) a)
  calc
    _=(Nat.card (Family τ k l G s M κ hN r c a)*a.factorial)*M.factorial:=by ac_rfl
    _≤(Nat.card (MaskedSeed.KappaSeed τ k l G s M κ)*Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*(r+c+a)^a)*M.factorial:=
      Nat.mul_le_mul_right _ hp
    _=(Nat.card (MaskedSeed.KappaSeed τ k l G s M κ)*M.factorial)*Nat.card (GlobalSlots (productDegree τ k l))^a*2^r*(r+c+a)^a:=by ac_rfl
    _≤_:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs))

 theorem exists_family_profile (τ : Fin N→ FramedShape) (k : Fin N→ Fin 3) (l : Fin N→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (s M κ : ℕ) (hN : 0< N) (P : Pattern τ k l G s M κ) :
    ∃r c a,∃U : Family τ k l G s M κ hN r c a,U.2.val=P:=by
  let C:=code τ k l G s M κ P
  let D:=datum τ k l G s M κ C
  let hD:=covered τ k l G s M κ C hN
  let p:=rawSlotMatching τ k l P.raw
  let r:=(rowControls (wholeRun D hD p)).length
  let c:=(circleLengths (wholeRun D hD p)).length
  let a:=(profileLengths D hD p).sum
  have ht : (anchoredState D p).2.length=0:=by
    have h:=actualCode_anchoredState τ k l G P.raw P.noCommon P.rows s M κ P.maskCard P.added P.continuation
    exact congrArg (fun st : Finset (GlobalSlots (productDegree τ k l))×List (GlobalSlots (productDegree τ k l))=>st.2.length) h
  refine ⟨r,c,a,⟨C,⟨P,rfl,ht,rfl,rfl,rfl⟩⟩,rfl⟩

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.MaskedAlternating.Profile

end
