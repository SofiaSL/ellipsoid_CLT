import graph.matching.anchored
import graph.vertical.root.pair.geometry.gram_slot_transport
import graph.two.slot_row_mate_recovery
import graph.two.matching

/-!
# Anchored seed

This module collects the following parts, each in its own section:

- `anchored_seed_domain`: Literal source-root domains for the genuine geometry seed
- `anchored_seed_recovery`: Actual original-mate recovery from the joint anchored angle seed
- `anchored_seed_count`: The unordered actual root seed and its component-sensitive alphabet
-/

/-! ## `anchored_seed_domain` -/

section

/-! # Literal source-root domains for the genuine geometry seed

The root set consists of original anchored walk endpoints. The selected
row union remains an unordered subset. Its old, introduced, and free
non-root fibers are quartic from SourceGeometry; nonzero-sector roots
have six slots. No horizontal-shape assertion is imposed on a stem.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges RootPairAngular
namespace AnchoredSeed
variable {B : Type} [Fintype B]

omit [Fintype B] in
noncomputable def rootRow (τ : B→ FramedShape) (l : B→ℕ) (b : B) : PhysicalRow τ l:=
  Sum.inr ⟨b,Fin.last (l b)⟩

 omit [Fintype B] in
 theorem rootRow_injective (τ : B→ FramedShape) (l : B→ℕ) :
    Function.Injective (rootRow τ l):=by
  intro b c h
  exact congrArg (physicalRowCopy τ l) h

noncomputable def roots (τ : B→ FramedShape) (l : B→ℕ) : Finset (PhysicalRow τ l):=
  Finset.univ.image (rootRow τ l)

 theorem mem_roots (τ : B→ FramedShape) (l : B→ℕ) (r : PhysicalRow τ l) :
    r∈roots τ l ↔ ∃b,rootRow τ l b=r:=by
  simp only [roots,Finset.mem_image,Finset.mem_univ,true_and]

 theorem root_mem (τ : B→ FramedShape) (l : B→ℕ) (b : B) : rootRow τ l b∈roots τ l:=
  (mem_roots τ l _).mpr ⟨b,rfl⟩

 theorem roots_card (τ : B→ FramedShape) (l : B→ℕ) : (roots τ l).card=Fintype.card B:=by
  rw [roots,Finset.card_image_of_injective _ (rootRow_injective τ l),Finset.card_univ]

noncomputable def slotRow (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (z : GlobalSlots (productDegree τ k l)) : PhysicalRow τ l:=factorRow τ l z.1

 theorem nonroot_slot_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (r : PhysicalRow τ l) (hr : r∉roots τ l) :
    Nat.card {z : GlobalSlots (productDegree τ k l)//slotRow τ k l z=r}=4:=by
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
    · have he : q=Fin.last (l b):=Fin.ext (by have h:=q.isLt;change q.val=l b;omega)
      apply False.elim
      apply hr
      exact (mem_roots τ l _).mpr ⟨b,by simp only [rootRow,he]⟩

 theorem root_slot_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (hk : ∀b,k b≠0) (r : PhysicalRow τ l) (hr : r∈roots τ l) :
    Nat.card {z : GlobalSlots (productDegree τ k l)//slotRow τ k l z=r}=6:=by
  obtain ⟨b,rfl⟩:=(mem_roots τ l r).mp hr
  exact (anchoredRootSlots_card τ k l b).trans (ite_eq_right (hk b))

noncomputable def selectedRoots (τ : B→ FramedShape) (l : B→ℕ)
    (H : Finset (PhysicalRow τ l)) : Finset H:=
  Finset.univ.filter (fun r=> r.val∈roots τ l)

 theorem mem_selectedRoots (τ : B→ FramedShape) (l : B→ℕ)
    (H : Finset (PhysicalRow τ l)) (r : H) : r∈selectedRoots τ l H ↔ r.val∈roots τ l:=by
  simp only [selectedRoots,Finset.mem_filter,Finset.mem_univ,true_and]

noncomputable def selectedRootEquiv (τ : B→ FramedShape) (l : B→ℕ)
    (H : Finset (PhysicalRow τ l)) (hH : roots τ l⊆H) : selectedRoots τ l H≃ roots τ l where
  toFun r:=⟨r.val.val,(mem_selectedRoots τ l H r.val).mp r.property⟩
  invFun r:=⟨⟨r.val,hH r.property⟩,(mem_selectedRoots τ l H _).mpr r.property⟩
  left_inv r:=by apply Subtype.ext;apply Subtype.ext;rfl
  right_inv r:=by apply Subtype.ext;rfl

 theorem selectedRoots_card (τ : B→ FramedShape) (l : B→ℕ)
    (H : Finset (PhysicalRow τ l)) (hH : roots τ l⊆H) :
    (selectedRoots τ l H).card=Fintype.card B:=by
  have h:=Nat.card_congr (selectedRootEquiv τ l H hH)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,roots_card] using h

 theorem selectedInterior_card (τ : B→ FramedShape) (l : B→ℕ)
    (H : Finset (PhysicalRow τ l)) (hH : roots τ l⊆H) (M : ℕ)
    (hM : H.card=Fintype.card B+M) :
    Fintype.card (AnchoredNetwork.InteriorRow (selectedRoots τ l H))=M:=by
  change Fintype.card {r : H//¬r∈selectedRoots τ l H}=M
  simp only [Fintype.card_subtype_compl,Fintype.card_coe]
  rw [selectedRoots_card τ l H hH,hM]
  omega

noncomputable def angular (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (H : Finset (PhysicalRow τ l)) :=
  RowRestriction.matching (matching τ k l G) (slotRow τ k l) H
    (RowRestriction.closed_of_row_preserving _ _ _ (matching_row τ k l G))

 omit [Fintype B] in
 theorem angular_row (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (H : Finset (PhysicalRow τ l))
    (x : RowRestriction.Slots (slotRow τ k l) H) :
    RowRestriction.row (slotRow τ k l) H ((angular τ k l G H).val x)=
      RowRestriction.row (slotRow τ k l) H x:=by
  apply Subtype.ext
  exact matching_row τ k l G x.val

noncomputable def angleRow (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (H : Finset (PhysicalRow τ l)) :=
  AngularQuotient.row (angular τ k l G H) (RowRestriction.row (slotRow τ k l) H)

 theorem angle_row_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (hk : ∀b,k b≠0)
    (H : Finset (PhysicalRow τ l)) (r : H) :
    Nat.card {e : Edge (angular τ k l G H)//angleRow τ k l G H e=r}=
      if r∈selectedRoots τ l H then 3 else 2:=by
  have hs:=AngularQuotient.rowSlot_card (angular τ k l G H)
    (RowRestriction.row (slotRow τ k l) H) (angular_row τ k l G H) r
  have hf:=RowRestriction.row_fiber_card (slotRow τ k l) H r
  by_cases hr : r∈selectedRoots τ l H
  · have h6:=root_slot_card τ k l hk r.val ((mem_selectedRoots τ l H r).mp hr)
    rw [ite_eq_left hr]
    change Nat.card {x : RowRestriction.Slots (slotRow τ k l) H//
      RowRestriction.row (slotRow τ k l) H x=r}=
        2*Nat.card {e : Edge (angular τ k l G H)//angleRow τ k l G H e=r} at hs
    omega
  · have h4:=nonroot_slot_card τ k l G r.val (fun h=> hr ((mem_selectedRoots τ l H r).mpr h))
    rw [ite_eq_right hr]
    change Nat.card {x : RowRestriction.Slots (slotRow τ k l) H//
      RowRestriction.row (slotRow τ k l) H x=r}=
        2*Nat.card {e : Edge (angular τ k l G H)//angleRow τ k l G H e=r} at hs
    omega

end AnchoredSeed
end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace

end

/-! ## `anchored_seed_recovery` -/

section

/-! # Actual original-mate recovery from the joint anchored angle seed

The seed uses the literal selected row union, its computed angle matching,
and actual endpoint bits. Its root kernel is exactly the original raw
root kernel. Equal seeds recover every original mate on that selected
union; no initial closure word is added to this record.
-/
open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.AnchoredSeed
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges RootPairAngular
variable {B : Type} [Fintype B]

noncomputable def raw (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) (H : Finset (PhysicalRow τ l))
    (hP : RowRestriction.ClosedRows (rawSlotMatching τ k l P) (slotRow τ k l) H) :=
  RowRestriction.matching (rawSlotMatching τ k l P) (slotRow τ k l) H hP

 theorem commute_of_no_large (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀z,P.val z≠(matching τ k l G).val z)
    (hL : largePairSlots (rawSlotMatching τ k l P) (matching τ k l G)=∅)
    (z : GlobalSlots (productDegree τ k l)) :
    (rawSlotMatching τ k l P).val ((matching τ k l G).val z)=
      (matching τ k l G).val ((rawSlotMatching τ k l P).val z):=
  pairMatchings_commute_of_not_mem_largePairSlots _ _ hn z (by rw [hL];simp)

noncomputable def angleMatching (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (H : Finset (PhysicalRow τ l))
    (hP : RowRestriction.ClosedRows (rawSlotMatching τ k l P) (slotRow τ k l) H)
    (hc : ∀z,(rawSlotMatching τ k l P).val ((matching τ k l G).val z)=
      (matching τ k l G).val ((rawSlotMatching τ k l P).val z))
    (hn : ∀z,P.val z≠(matching τ k l G).val z) :=
  AngularQuotient.pairing (raw τ k l P H hP) (angular τ k l G H)
    (RowRestriction.angular_commute _ _ _ _ hP
      (RowRestriction.closed_of_row_preserving _ _ _ (matching_row τ k l G)) hc)
    (RowRestriction.no_common_mate _ _ _ _ hP
      (RowRestriction.closed_of_row_preserving _ _ _ (matching_row τ k l G)) hn)

 omit [Fintype B] in
 theorem angle_setoid (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (H : Finset (PhysicalRow τ l))
    (hP : RowRestriction.ClosedRows (rawSlotMatching τ k l P) (slotRow τ k l) H)
    (hc : ∀z,(rawSlotMatching τ k l P).val ((matching τ k l G).val z)=
      (matching τ k l G).val ((rawSlotMatching τ k l P).val z))
    (hn : ∀z,P.val z≠(matching τ k l G).val z) :
    imageSetoid (angleMatching τ k l G P H hP hc hn) (angleRow τ k l G H)=
      Setoid.comap (Subtype.val : H→ PhysicalRow τ l)
        (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)):=by
  exact (AngularQuotient.rowSetoid_eq _ _ _ _ _ (angular_row τ k l G H)).trans
    (RowRestriction.row_setoid_eq_comap _ _ _ hP)

noncomputable def rootClassCount (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (P : RawPairing τ k l) : ℕ:=
  Nat.card (Quotient (Setoid.comap (Subtype.val : roots τ l→ PhysicalRow τ l)
    (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l))))

noncomputable def rootQuotientEquiv (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (H : Finset (PhysicalRow τ l)) (hH : roots τ l⊆H)
    (hP : RowRestriction.ClosedRows (rawSlotMatching τ k l P) (slotRow τ k l) H)
    (hc : ∀z,(rawSlotMatching τ k l P).val ((matching τ k l G).val z)=
      (matching τ k l G).val ((rawSlotMatching τ k l P).val z))
    (hn : ∀z,P.val z≠(matching τ k l G).val z) :
    Quotient (Setoid.comap (Subtype.val : selectedRoots τ l H→ H)
      (imageSetoid (angleMatching τ k l G P H hP hc hn) (angleRow τ k l G H)))≃
    Quotient (Setoid.comap (Subtype.val : roots τ l→ PhysicalRow τ l)
      (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l))) where
  toFun:=Quotient.map (selectedRootEquiv τ l H hH) (by
    intro a b hab
    change (imageSetoid (angleMatching τ k l G P H hP hc hn) (angleRow τ k l G H)).r a.val b.val at hab
    have he:=congrArg (fun s : Setoid H=> s.r a.val b.val) (angle_setoid τ k l G P H hP hc hn)
    have hh : (Setoid.comap (Subtype.val : H→ PhysicalRow τ l)
        (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l))).r a.val b.val := he ▸ hab
    exact hh)
  invFun:=Quotient.map (selectedRootEquiv τ l H hH).symm (by
    intro a b hab
    change (imageSetoid (angleMatching τ k l G P H hP hc hn) (angleRow τ k l G H)).r
      ((selectedRootEquiv τ l H hH).symm a).val ((selectedRootEquiv τ l H hH).symm b).val
    have he:=congrArg (fun s : Setoid H=> s.r
      ((selectedRootEquiv τ l H hH).symm a).val ((selectedRootEquiv τ l H hH).symm b).val)
        (angle_setoid τ k l G P H hP hc hn)
    exact he.symm ▸ hab)
  left_inv:=by
    intro C
    induction C using Quotient.inductionOn with
    | h a=> exact congrArg (Quotient.mk _) ((selectedRootEquiv τ l H hH).symm_apply_apply a)
  right_inv:=by
    intro C
    induction C using Quotient.inductionOn with
    | h a=> exact congrArg (Quotient.mk _) ((selectedRootEquiv τ l H hH).apply_symm_apply a)

abbrev Seed (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (H : Finset (PhysicalRow τ l)) (c : ℕ) :=
  AnchoredNetwork.AnchoredCubicFamily (angleRow τ k l G H) (selectedRoots τ l H) c ×
    (Edge (angular τ k l G H)→ Fin 2)

noncomputable def code (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (H : Finset (PhysicalRow τ l)) (hH : roots τ l⊆H)
    (hP : RowRestriction.ClosedRows (rawSlotMatching τ k l P) (slotRow τ k l) H)
    (hc : ∀z,(rawSlotMatching τ k l P).val ((matching τ k l G).val z)=
      (matching τ k l G).val ((rawSlotMatching τ k l P).val z))
    (hn : ∀z,P.val z≠(matching τ k l G).val z) (c : ℕ) (hcount : rootClassCount τ k l P=c) :
    Seed τ k l G H c :=
  (⟨angleMatching τ k l G P H hP hc hn,(Nat.card_congr (rootQuotientEquiv τ k l G P H hH hP hc hn)).trans hcount⟩,
    AngularQuotient.portBit (raw τ k l P H hP) (angular τ k l G H))

 theorem code_recovers_original_mates (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P U : RawPairing τ k l)
    (H : Finset (PhysicalRow τ l)) (hH : roots τ l⊆H)
    (hP : RowRestriction.ClosedRows (rawSlotMatching τ k l P) (slotRow τ k l) H)
    (hU : RowRestriction.ClosedRows (rawSlotMatching τ k l U) (slotRow τ k l) H)
    (hcP : ∀z,(rawSlotMatching τ k l P).val ((matching τ k l G).val z)=
      (matching τ k l G).val ((rawSlotMatching τ k l P).val z))
    (hcU : ∀z,(rawSlotMatching τ k l U).val ((matching τ k l G).val z)=
      (matching τ k l G).val ((rawSlotMatching τ k l U).val z))
    (hnP : ∀z,P.val z≠(matching τ k l G).val z)
    (hnU : ∀z,U.val z≠(matching τ k l G).val z)
    (c : ℕ) (hcountP : rootClassCount τ k l P=c) (hcountU : rootClassCount τ k l U=c)
    (he : code τ k l G P H hH hP hcP hnP c hcountP=
      code τ k l G U H hH hU hcU hnU c hcountU)
    (z : GlobalSlots (productDegree τ k l)) (hz : slotRow τ k l z∈H) : P.val z=U.val z:=by
  have ha : angleMatching τ k l G P H hP hcP hnP=angleMatching τ k l G U H hU hcU hnU:=
    congrArg Subtype.val (congrArg Prod.fst he)
  have hm:=congrArg (fun N=> fun x=> N.val x) ha
  have hb:=congrArg Prod.snd he
  have hp:=AngularQuotient.original_matching_ext (raw τ k l P H hP) (raw τ k l U H hU)
    (angular τ k l G H)
    (RowRestriction.angular_commute _ _ _ _ hP
      (RowRestriction.closed_of_row_preserving _ _ _ (matching_row τ k l G)) hcP)
    (RowRestriction.angular_commute _ _ _ _ hU
      (RowRestriction.closed_of_row_preserving _ _ _ (matching_row τ k l G)) hcU) hm hb
  exact RowRestriction.agreement_recovers_original_mates _ _ _ _ hP hU hp z hz

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.AnchoredSeed

end

/-! ## `anchored_seed_count` -/

section

/-! # The unordered actual root seed and its component-sensitive alphabet

This independent finite carrier chooses an unordered anchored row union,
then its joint terminal/pruning angle code and genuine endpoint bits.
The true continuation identity fixes the component exponent. The total
mate replay is defined on arbitrary records and recovers the actual raw
matching on the entire anchored union, so no closure word is counted twice.
-/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.AnchoredSeed
open InitialWrapHermite HorizontalSpaceSupport MatchingFiber MatchingEdges RootPairAngular QuotientAnchorLedger
variable {B : Type} [Fintype B]
noncomputable local instance seedEdgeFintype {X : Type} [Finite X]
    (T : Wick.Pairing (id : X→ X)) : Fintype (Edge T):=Fintype.ofFinite _

 theorem angle_card (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (hk : ∀b,k b≠0)
    (H : Finset (PhysicalRow τ l)) (hH : roots τ l⊆H) (M : ℕ)
    (hM : H.card=Fintype.card B+M) :
    Nat.card (Edge (angular τ k l G H))=3*Fintype.card B+2*M:=by
  have hs : (∑r : H,Nat.card {e : Edge (angular τ k l G H)//angleRow τ k l G H e=r})=
      Nat.card (Edge (angular τ k l G H)):=by
    simpa only [Nat.card_sigma] using Nat.card_congr (Equiv.sigmaFiberEquiv (angleRow τ k l G H))
  have hb : (∑r : H,if r∈selectedRoots τ l H then (1 : ℕ) else 0)=(selectedRoots τ l H).card:=by
    have he : (Finset.univ.filter (fun r : H=> r∈selectedRoots τ l H))=selectedRoots τ l H:=by
      ext r
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    simpa only [Nat.cast_id,he] using Finset.sum_boole (R:=ℕ)
      (fun r : H=> r∈selectedRoots τ l H) Finset.univ
  calc
    _=∑r : H,Nat.card {e : Edge (angular τ k l G H)//angleRow τ k l G H e=r}:=hs.symm
    _=∑r : H,(2+(if r∈selectedRoots τ l H then 1 else 0)):=by
      apply Finset.sum_congr rfl
      intro r hr
      rw [angle_row_card τ k l G hk H r]
      split_ifs <;> rfl
    _=3*Fintype.card B+2*M:=by
      rw [Finset.sum_add_distrib,hb]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_coe]
      rw [selectedRoots_card τ l H hH,hM]
      simp only [Nat.cast_id]
      omega

 theorem seed_card_le (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (hk : ∀b,k b≠0)
    (H : Finset (PhysicalRow τ l)) (hH : roots τ l⊆H) (M : ℕ)
    (hM : H.card=Fintype.card B+M) (c : ℕ) :
    Nat.card (Seed τ k l G H c)≤
      (512^Fintype.card B*(Fintype.card B)^(3*Fintype.card B/2-2*c))*
        (3*Fintype.card B+2*M)^M*2^(3*Fintype.card B+2*M):=by
  have h2 (r : H) (hr : r∉selectedRoots τ l H) :
      Nat.card {e : Edge (angular τ k l G H)//angleRow τ k l G H e=r}=2:=by
    simpa only [ite_eq_right hr] using angle_row_card τ k l G hk H r
  have h3 (r : H) (hr : r∈selectedRoots τ l H) :
      Nat.card {e : Edge (angular τ k l G H)//angleRow τ k l G H e=r}=3:=by
    simpa only [ite_eq_left hr] using angle_row_card τ k l G hk H r
  have hc:=AnchoredNetwork.anchoredCubicFamily_card_le (angleRow τ k l G H)
    (selectedRoots τ l H) h2 h3 c
  simp only [←Nat.card_eq_fintype_card] at hc
  have hi : Nat.card (AnchoredNetwork.InteriorRow (selectedRoots τ l H))=M:=by
    rw [Nat.card_eq_fintype_card]
    exact selectedInterior_card τ l H hH M hM
  have hc' : Nat.card (AnchoredNetwork.AnchoredCubicFamily (angleRow τ k l G H) (selectedRoots τ l H) c)≤
      (512^Fintype.card B*(Fintype.card B)^(3*Fintype.card B/2-2*c))*(3*Fintype.card B+2*M)^M:=by
    simpa only [selectedRoots_card τ l H hH,hi,
      angle_card τ k l G hk H hH M hM] using hc
  have hb : Nat.card (Edge (angular τ k l G H)→ Fin 2)=2^(3*Fintype.card B+2*M):=by
    rw [Nat.card_fun,Nat.card_fin,angle_card τ k l G hk H hH M hM]
  change Nat.card (AnchoredNetwork.AnchoredCubicFamily (angleRow τ k l G H) (selectedRoots τ l H) c ×
    (Edge (angular τ k l G H)→ Fin 2))≤ _
  rw [Nat.card_prod,hb]
  exact Nat.mul_le_mul_right _ hc'

noncomputable def terminalCode (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (hk : ∀b,k b≠0)
    (H : Finset (PhysicalRow τ l)) (c : ℕ) (C : Seed τ k l G H c) :=
  (AnchoredNetwork.anchoredCubicCode (angleRow τ k l G H) (selectedRoots τ l H)
    (fun r hr=>by simpa only [ite_eq_right hr] using angle_row_card τ k l G hk H r)
    (fun r hr=>by simpa only [ite_eq_left hr] using angle_row_card τ k l G hk H r) c C.1,C.2)

 theorem terminalCode_injective (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (hk : ∀b,k b≠0)
    (H : Finset (PhysicalRow τ l)) (c : ℕ) :
    Function.Injective (terminalCode τ k l G hk H c):=by
  intro C D he
  have h2 (r : H) (hr : r∉selectedRoots τ l H) :
      Nat.card {e : Edge (angular τ k l G H)//angleRow τ k l G H e=r}=2:=by
    simpa only [ite_eq_right hr] using angle_row_card τ k l G hk H r
  have h3 (r : H) (hr : r∈selectedRoots τ l H) :
      Nat.card {e : Edge (angular τ k l G H)//angleRow τ k l G H e=r}=3:=by
    simpa only [ite_eq_left hr] using angle_row_card τ k l G hk H r
  have hf : AnchoredNetwork.anchoredCubicCode (angleRow τ k l G H) (selectedRoots τ l H) h2 h3 c C.1=
      AnchoredNetwork.anchoredCubicCode (angleRow τ k l G H) (selectedRoots τ l H) h2 h3 c D.1:=
    congrArg Prod.fst he
  have hs:=congrArg (fun Z=>Z.2) he
  change C.2=D.2 at hs
  exact Prod.ext (AnchoredNetwork.anchoredCubicCode_injective _ _ h2 h3 c hf) hs

 theorem seed_components_le_half (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (hk : ∀b,k b≠0)
    (H : Finset (PhysicalRow τ l)) (hH : roots τ l⊆H) (c : ℕ) (C : Seed τ k l G H c) :
    2*c≤ Fintype.card B:=by
  let N:=(terminalCode τ k l G hk H c C).1.1
  have h:=CubicExploration.two_mul_components_le_rows N.val
  rw [N.property,Fintype.card_coe,selectedRoots_card τ l H hH] at h
  exact h

abbrev UnionSeed (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (M c : ℕ) :=
  ΣH : AnchoredNetwork.AnchoredRowSubset (roots τ l) M,Seed τ k l G H.val c

 theorem unionSeed_card_le (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (hk : ∀b,k b≠0) (M c : ℕ) :
    Nat.card (UnionSeed τ k l G M c)≤
      (Fintype.card (PhysicalRow τ l)-Fintype.card B).choose M*
      ((512^Fintype.card B*(Fintype.card B)^(3*Fintype.card B/2-2*c))*
        (3*Fintype.card B+2*M)^M*2^(3*Fintype.card B+2*M)):=by
  let A:=(512^Fintype.card B*(Fintype.card B)^(3*Fintype.card B/2-2*c))*
    (3*Fintype.card B+2*M)^M*2^(3*Fintype.card B+2*M)
  have hcard : Nat.card (UnionSeed τ k l G M c)≤
      Nat.card (AnchoredNetwork.AnchoredRowSubset (roots τ l) M)*A:=by
    change Nat.card (ΣH : AnchoredNetwork.AnchoredRowSubset (roots τ l) M,Seed τ k l G H.val c)≤ _
    rw [Nat.card_sigma]
    calc
      _≤∑H : AnchoredNetwork.AnchoredRowSubset (roots τ l) M,A:=by
        apply Finset.sum_le_sum
        intro H hH
        apply seed_card_le τ k l G hk H.val H.property.1 M
        simpa only [roots_card] using H.property.2
      _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]
  have hH:=AnchoredNetwork.anchoredRowSubset_card_le (roots τ l) M
  rw [roots_card] at hH
  exact hcard.trans (Nat.mul_le_mul_right A hH)

 theorem unionSeed_card_mul_factorial_le (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (hk : ∀b,k b≠0) (M c κ : ℕ)
    (hκ : κ+2*c=Fintype.card B+M) :
    Nat.card (UnionSeed τ k l G M c)*M.factorial≤
      (Fintype.card (PhysicalRow τ l)-Fintype.card B)^M*
      ((512^Fintype.card B*(Fintype.card B)^(Fintype.card B/2+κ-M))*
        (3*Fintype.card B+2*M)^M*2^(3*Fintype.card B+2*M)):=by
  have he : 3*Fintype.card B/2-2*c=Fintype.card B/2+κ-M:=by omega
  let A:=(512^Fintype.card B*(Fintype.card B)^(3*Fintype.card B/2-2*c))*
    (3*Fintype.card B+2*M)^M*2^(3*Fintype.card B+2*M)
  have hcard : Nat.card (UnionSeed τ k l G M c)≤
      Nat.card (AnchoredNetwork.AnchoredRowSubset (roots τ l) M)*A:=by
    change Nat.card (ΣH : AnchoredNetwork.AnchoredRowSubset (roots τ l) M,Seed τ k l G H.val c)≤ _
    rw [Nat.card_sigma]
    calc
      _≤∑H : AnchoredNetwork.AnchoredRowSubset (roots τ l) M,A:=by
        apply Finset.sum_le_sum
        intro H hH
        apply seed_card_le τ k l G hk H.val H.property.1 M
        simpa only [roots_card] using H.property.2
      _=_:=by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,Nat.cast_id]
  have hs:=AnchoredNetwork.anchoredRowSubset_card_mul_factorial_le (roots τ l) M
  rw [roots_card] at hs
  calc
    _≤(Nat.card (AnchoredNetwork.AnchoredRowSubset (roots τ l) M)*A)*M.factorial:=
      Nat.mul_le_mul_right _ hcard
    _=(Nat.card (AnchoredNetwork.AnchoredRowSubset (roots τ l) M)*M.factorial)*A:=by ac_rfl
    _≤(Fintype.card (PhysicalRow τ l)-Fintype.card B)^M*A:=Nat.mul_le_mul_right A hs
    _=_:=by dsimp only [A];rw [he]

noncomputable def decodeAngleMate {X : Type} (T : Wick.Pairing (id : X→ X))
    (A : Wick.Pairing (id : Edge T→ Edge T)) (bits : Edge T→ Fin 2) (x : X) : X:=
  let e:=edgeOf T x
  let y:=endpoint T (A.val e) (bits e)
  if x=endpoint0 T e then y else T.val y

 theorem decodeAngleMate_actual {X : Type} (P T : Wick.Pairing (id : X→ X))
    (hc : ∀x,P.val (T.val x)=T.val (P.val x)) (hn : ∀x,P.val x≠T.val x) (x : X) :
    decodeAngleMate T (AngularQuotient.pairing P T hc hn) (AngularQuotient.portBit P T) x=P.val x:=by
  have hm : endpoint T ((AngularQuotient.pairing P T hc hn).val (edgeOf T x))
      (AngularQuotient.portBit P T (edgeOf T x))=P.val (endpoint0 T (edgeOf T x)):=
    AngularQuotient.mate_endpoint0 P T hc (edgeOf T x)
  by_cases hx : x=endpoint0 T (edgeOf T x)
  · simp only [decodeAngleMate,ite_eq_left hx]
    exact hm.trans (congrArg P.val hx.symm)
  · simp only [decodeAngleMate,ite_eq_right hx]
    have he:=((edgeOf_eq_iff_endpoints T x (edgeOf T x)).mp rfl).resolve_left hx
    change T.val (endpoint T ((AngularQuotient.pairing P T hc hn).val (edgeOf T x))
      (AngularQuotient.portBit P T (edgeOf T x)))=P.val x
    exact (congrArg T.val hm).trans ((hc (endpoint0 T (edgeOf T x))).symm.trans (congrArg P.val he.symm))

noncomputable def decode (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (M c : ℕ) (C : UnionSeed τ k l G M c)
    (z : GlobalSlots (productDegree τ k l)) : Option (GlobalSlots (productDegree τ k l)):=
  if hz : slotRow τ k l z∈C.1.val then some
    ((decodeAngleMate (angular τ k l G C.1.val) C.2.1.val C.2.2 ⟨z,hz⟩).val) else none

noncomputable def actualUnionCode (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀z,P.val z≠(matching τ k l G).val z)
    (hL : largePairSlots (rawSlotMatching τ k l P) (matching τ k l G)=∅)
    (M c : ℕ)
    (hM : addedRows (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)=M)
    (hc : rootClassCount τ k l P=c) : UnionSeed τ k l G M c:=
  let H:=anchoredSupport (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)
  let hH:=roots_subset_anchoredSupport (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)
  ⟨⟨H,hH,by
    have h:=anchoredSupport_card_eq_root_add_added
      (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)
    simpa only [H,hM] using h⟩,
   code τ k l G P H hH (RowRestriction.anchoredSupport_closed _ _ _)
     (commute_of_no_large τ k l G P hn hL) hn c hc⟩

 theorem actualUnionCode_decode (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P : RawPairing τ k l)
    (hn : ∀z,P.val z≠(matching τ k l G).val z)
    (hL : largePairSlots (rawSlotMatching τ k l P) (matching τ k l G)=∅)
    (M c : ℕ)
    (hM : addedRows (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)=M)
    (hc : rootClassCount τ k l P=c) (z : GlobalSlots (productDegree τ k l))
    (hz : slotRow τ k l z∈anchoredSupport (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)) :
    decode τ k l G M c (actualUnionCode τ k l G P hn hL M c hM hc) z=some (P.val z):=by
  dsimp only [decode,actualUnionCode]
  rw [dite_eq_left hz]
  apply congrArg some
  let H:=anchoredSupport (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)
  have hP : RowRestriction.ClosedRows (rawSlotMatching τ k l P) (slotRow τ k l) H:=
    RowRestriction.anchoredSupport_closed _ _ _
  have hT:=RowRestriction.closed_of_row_preserving (matching τ k l G) (slotRow τ k l) H (matching_row τ k l G)
  have hcomm:=RowRestriction.angular_commute _ _ _ _ hP hT (commute_of_no_large τ k l G P hn hL)
  have hne:=RowRestriction.no_common_mate _ _ _ _ hP hT hn
  exact congrArg Subtype.val (decodeAngleMate_actual (raw τ k l P H hP) (angular τ k l G H)
    hcomm hne (⟨z,hz⟩ : RowRestriction.Slots (slotRow τ k l) H))

 theorem actualUnionCode_agreement_recovers (τ : B→ FramedShape) (k : B→ Fin 3) (l : B→ℕ)
    (G : ∀b,SourceGeometry (τ b)) (P U : RawPairing τ k l)
    (hnP : ∀z,P.val z≠(matching τ k l G).val z)
    (hnU : ∀z,U.val z≠(matching τ k l G).val z)
    (hLP : largePairSlots (rawSlotMatching τ k l P) (matching τ k l G)=∅)
    (hLU : largePairSlots (rawSlotMatching τ k l U) (matching τ k l G)=∅)
    (M c : ℕ)
    (hMP : addedRows (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)=M)
    (hMU : addedRows (imageSetoid (rawSlotMatching τ k l U) (slotRow τ k l)) (roots τ l)=M)
    (hcP : rootClassCount τ k l P=c) (hcU : rootClassCount τ k l U=c)
    (he : actualUnionCode τ k l G P hnP hLP M c hMP hcP=
      actualUnionCode τ k l G U hnU hLU M c hMU hcU)
    (z : GlobalSlots (productDegree τ k l))
    (hz : slotRow τ k l z∈anchoredSupport (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)) :
    P.val z=U.val z:=by
  have hH:=congrArg (fun C : UnionSeed τ k l G M c=> C.1.val) he
  change anchoredSupport (imageSetoid (rawSlotMatching τ k l P) (slotRow τ k l)) (roots τ l)=
    anchoredSupport (imageSetoid (rawSlotMatching τ k l U) (slotRow τ k l)) (roots τ l) at hH
  have hzU : slotRow τ k l z∈anchoredSupport (imageSetoid (rawSlotMatching τ k l U) (slotRow τ k l)) (roots τ l):=
    hH ▸ hz
  have hd:=congrArg (fun C : UnionSeed τ k l G M c=> decode τ k l G M c C z) he
  rw [actualUnionCode_decode τ k l G P hnP hLP M c hMP hcP z hz,
      actualUnionCode_decode τ k l G U hnU hLU M c hMU hcU z hzU] at hd
  exact Option.some.inj hd

end EllipsoidFitting.Graph.VerticalRootPairGramWick.RootPairTrace.AnchoredSeed

end
