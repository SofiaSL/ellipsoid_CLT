import graph.offdiag.schur.open.clean
import graph.offdiag.schur.actual.root_mass
import graph.offdiag.schur.clean.partner_transport
import graph.offdiag.schur.normal.clean
import graph.offdiag.gram.core.path_finite_weight
import graph.stationary.open_clean_row_fibers

/-!
# Clean row fibers

This module collects the following parts, each in its own section:

- `clean_interval_slots`: Original-slot embedding for every unchanged actual copy under the same-copy OPEN clean cell. Its leading intervals keep their literal chronology and raw mates; no source-fixation or generated-kernel p
- `clean_partner_transport`: Literal transport of every retained original Gram cell through the same-copy open insertion. The edge map is injective, and all four ports are transported by the original-slot embedding. No row, circl
- `clean_edge_partition`: Every original Gram edge of a same-copy open insertion is uniquely old or one of the two genuine fresh edges, including terminal gaps. This partition has no generated support or clean-carrier premise.
- `clean_carrier`: Complete actual clean-edge carrier of a same-copy OPEN insertion. Both fresh original edges form a genuine cell; old/fresh mixed partners are impossible, and every retained cell is read without a kern
- `clean_cell_data`: Actual mate and both computed cell permutations across the full same-copy OPEN clean carrier. The sorted construction contributes its one true port permutation and no independent receiver orientation.
- `clean_signed_weight`: Exact actual signed finite-label weight of a genuine open clean cell. The full independent label equivalence is used before any absolute value; all original output/root-circle weights remain on the ol
- `clean_slot_rows`: Literal physical old/fresh coproduct and original slot rows for a same-copy OPEN insertion, including terminal gaps.
- `clean_row_fibers`: Every actual generated row fiber of the OPEN clean insertion is computed from its full original source chart.
-/

/-! ## `clean_interval_slots` -/

section

/-! Original-slot embedding for every unchanged actual copy under the
same-copy OPEN clean cell. Its leading intervals keep their literal
chronology and raw mates; no source-fixation or generated-kernel premise
is substituted for the original-slot chart. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {n : ℕ}

noncomputable def openCleanOldSlots (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) :
    GlobalSlots (sectorDegree τ (setLength l b n) s)↪
      GlobalSlots (sectorDegree τ (setLength l b (n+2)) s) :=
  (slotEquiv τ l s b n).symm.toEmbedding.trans
    (Function.Embedding.inl.trans (openCleanSlotEquiv τ l s b L).toEmbedding)

omit [Fintype I] in
theorem openCleanOldSlots_chart (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n)) :
    openCleanOldSlots τ l s b L (slotEquiv τ l s b n z)=openCleanSlotEquiv τ l s b L (.inl z) := by
  simp only [openCleanOldSlots,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply,Function.Embedding.inl_apply]

omit [Fintype I] in
theorem openCleanOldSlots_mate (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (z : GlobalSlots (sectorDegree τ (setLength l b n) s)) :
    (openCleanRaw τ l s b L side π P).val (openCleanOldSlots τ l s b L z)=
      openCleanOldSlots τ l s b L ((rawPairingEquiv τ l s b n P).val z) := by
  obtain ⟨z,rfl⟩:=(slotEquiv τ l s b n).surjective z
  rw [openCleanOldSlots_chart,rawPairingEquiv_mate,openCleanOldSlots_chart]
  exact openCleanRaw_old τ l s b L side π P z

omit [Fintype I] in
private theorem originalSlot_ext {τ : I→ FramedShape} {l : I→ℕ} {s : I→ Fin 2}
    (x y : GlobalSlots (sectorDegree τ l s)) (hf : x.1=y.1) (ho : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨f,a⟩
  rcases y with ⟨g,b⟩
  change f=g at hf
  subst g
  have h : a=b:=Fin.ext ho
  subst b
  rfl

omit [Fintype I] in
private theorem slotEquiv_other_gram (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (N : ℕ) (c : I) (hc : c≠b) (e : Fin (l c)) (u : Fin 4) :
    slotEquiv τ l s b N
      ⟨.inl (.inl ⟨c,.inr (⟨e.val,by simpa only [setLength_other l b c 0 hc] using e.isLt⟩,u)⟩),
        ⟨0,by change 0<1;omega⟩⟩=
      actualGramSlot τ (setLength l b N) s c
        ⟨e.val,by simpa only [setLength_other l b c N hc] using e.isLt⟩ u := by
  apply originalSlot_ext
  · rw [slotEquiv_factor]
    dsimp only [factorEquiv]
    simp only [Equiv.coe_fn_mk,factorForward,dite_eq_right hc]
    rfl
  · rfl

omit [Fintype I] in
theorem openCleanOldSlots_other_gram (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) (c : I) (hc : c≠b)
    (e : Fin (l c)) (u : Fin 4) :
    openCleanOldSlots τ l s b L
      (actualGramSlot τ (setLength l b n) s c
        ⟨e.val,by simpa only [setLength_other l b c n hc] using e.isLt⟩ u)=
      actualGramSlot τ (setLength l b (n+2)) s c
        ⟨e.val,by simpa only [setLength_other l b c (n+2) hc] using e.isLt⟩ u := by
  rw [←slotEquiv_other_gram τ l s b n c hc e u,openCleanOldSlots_chart]
  let f : RetainedFactor τ l b:=.inl ⟨c,.inr
    (⟨e.val,by simpa only [setLength_other l b c 0 hc] using e.isLt⟩,u)⟩
  let v : Fin (retainedDegree τ l s b f):=⟨0,by change 0<1;omega⟩
  change slotEquiv τ l s b (n+2)
    (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree τ l s b) L (.inl ⟨.inl f,v⟩))=_
  exact (congrArg (slotEquiv τ l s b (n+2))
    (StationaryGramSource.OpenClean.cleanSlotEquiv_source (retainedDegree τ l s b) L f v)).trans
      (slotEquiv_other_gram τ l s b (n+2) c hc e u)

omit [Fintype I] in
theorem openCleanOtherLengthEq (l : I→ℕ) (b c : I) (hc : c≠b) :
    setLength l b n c=setLength l b (n+2) c :=
  (setLength_other l b c n hc).trans (setLength_other l b c (n+2) hc).symm

private theorem castSiteLength {a b : ℕ} (h : a=b) (J : Site a) :
    (siteLengthCast h J).length=J.length := by cases h;rfl

omit [Fintype I] in
theorem openClean_other_leading_iff (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n) (c : I) (hc : c≠b)
    (hp : ActualCopyProper τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c)
    (hp' : ActualCopyProper τ (setLength l b (n+2)) s (openCleanRaw τ l s b L side π P) c)
    (J : Site (setLength l b n c)) :
    ActualCopyLeading τ (setLength l b (n+2)) s (openCleanRaw τ l s b L side π P) c hp'
      (siteLengthCast (openCleanOtherLengthEq (n:=n) l b c hc) J)↔
      ActualCopyLeading τ (setLength l b n) s (rawPairingEquiv τ l s b n P) c hp J := by
  let lo:=setLength l b n
  let up:=setLength l b (n+2)
  let h:=openCleanOtherLengthEq (n:=n) l b c hc
  let K:=siteLengthCast h J
  let hL:=castSiteLength h J
  apply actualInterval_leading_iff τ lo up s c c _ _ (openCleanOldSlots τ l s b L) J K hL _
    (openCleanOldSlots_mate τ l s b L side π P) hp hp'
  intro z
  let w:=gramWickSlotLengthCast hL z
  let e : Fin (l c):=⟨(edge J w.1.1).val,by
    have hh:=(edge J w.1.1).isLt
    simpa only [lo,setLength_other l b c n hc] using hh⟩
  have hRet:=openCleanOldSlots_other_gram τ l s b L c hc e w.1.2
  have hlo : (⟨e.val,by simpa only [lo,setLength_other l b c n hc] using e.isLt⟩ : Fin (lo c))=
      edge J w.1.1 := Fin.ext rfl
  have he : edge K z.1.1=
      (⟨e.val,by simpa only [up,setLength_other l b c (n+2) hc] using e.isLt⟩ : Fin (up c)) := by
    apply Fin.ext
    change K.start+z.1.1.val=J.start+w.1.1.val
    rw [siteLengthCast_start]
    exact congrArg (fun a : ℕ=>J.start+a) (gramWickSlotLengthCast_edge_val hL z).symm
  have hu : z.1.2=w.1.2:=(gramWickSlotLengthCast_port hL z).symm
  exact (congrArg₂ (actualGramSlot τ up s c) he hu).trans
    (hRet.symm.trans (congrArg (fun a=>openCleanOldSlots τ l s b L
      (actualGramSlot τ lo s c a w.1.2)) hlo))

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_partner_transport` -/

section

/-! Literal transport of every retained original Gram cell through the
same-copy open insertion. The edge map is injective, and all four ports
are transported by the original-slot embedding. No row, circle or
numerical kernel assumption is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}

noncomputable def openCleanOldEdgeFiber (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (j : I) :
    Fin (setLength l b n j)↪Fin (setLength l b (n+2) j) := by
  by_cases hj : j=b
  · subst j
    exact (finCongr (setLength_same l b n)).toEmbedding.trans
      ((Function.Embedding.inl.trans (FiniteOpenDoubleGap.edgeEquiv L).toEmbedding).trans
        (finCongr (setLength_same l b (n+2)).symm).toEmbedding)
  · exact (finCongr ((setLength_other l b j n hj).trans
      (setLength_other l b j (n+2) hj).symm)).toEmbedding

noncomputable def openCleanOldEdge (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) :
    OriginalGramEdge (setLength l b n)↪OriginalGramEdge (setLength l b (n+2)) :=
  Function.Embedding.sigmaMap (Function.Embedding.refl I) (openCleanOldEdgeFiber l b L)

omit [Fintype I] in
@[simp] theorem openCleanOldEdge_selected (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (e : Fin n) :
    openCleanOldEdge l b L ⟨b,⟨e.val,by simpa only [setLength_same] using e.isLt⟩⟩=
      ⟨b,⟨(FiniteOpenDoubleGap.edgeEquiv L (.inl e)).val,by
        simpa only [setLength_same] using (FiniteOpenDoubleGap.edgeEquiv L (.inl e)).isLt⟩⟩ := by
  change (⟨b,openCleanOldEdgeFiber l b L b
    ⟨e.val,by simpa only [setLength_same] using e.isLt⟩⟩ :
      OriginalGramEdge (setLength l b (n+2)))=_
  simp only [openCleanOldEdgeFiber
    ]; rfl

omit [Fintype I] in
@[simp] theorem openCleanOldEdge_other (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (j : I) (hj : j≠b) (e : Fin (l j)) :
    openCleanOldEdge l b L ⟨j,⟨e.val,by simpa only [setLength_other l b j n hj] using e.isLt⟩⟩=
      ⟨j,⟨e.val,by simpa only [setLength_other l b j (n+2) hj] using e.isLt⟩⟩ := by
  change (⟨j,openCleanOldEdgeFiber l b L j
    ⟨e.val,by simpa only [setLength_other l b j n hj] using e.isLt⟩⟩ :
      OriginalGramEdge (setLength l b (n+2)))=_
  simp only [openCleanOldEdgeFiber,dite_eq_right hj,Equiv.toEmbedding_apply]
  rfl

omit [Fintype I] in
theorem openCleanOldSlots_selected_gram (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) (e : Fin n) (u : Fin 4) :
    openCleanOldSlots τ l s b L
      (actualGramSlot τ (setLength l b n) s b
        ⟨e.val,by simpa only [setLength_same] using e.isLt⟩ u)=
      actualGramSlot τ (setLength l b (n+2)) s b
        ⟨(FiniteOpenDoubleGap.edgeEquiv L (.inl e)).val,by
          simpa only [setLength_same] using (FiniteOpenDoubleGap.edgeEquiv L (.inl e)).isLt⟩ u := by
  let z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n):=
    ⟨.inr (e,u),⟨0,by change 0<1;omega⟩⟩
  have hz : slotEquiv τ l s b n z=
      actualGramSlot τ (setLength l b n) s b
        ⟨e.val,by simpa only [setLength_same] using e.isLt⟩ u := rfl
  rw [←hz,openCleanOldSlots_chart]
  rfl

omit [Fintype I] in
theorem openCleanOldSlots_edge (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) (a : OriginalGramEdge (setLength l b n))
    (u t : Fin 2) :
    openCleanOldSlots τ l s b L (gramEdgeSlot τ (setLength l b n) s a u t)=
      gramEdgeSlot τ (setLength l b (n+2)) s (openCleanOldEdge l b L a) u t := by
  rcases a with ⟨j,e⟩
  let w : Fin 4:=⟨u.val+2*t.val,by have hu:=u.isLt;have ht:=t.isLt;omega⟩
  by_cases hj : j=b
  · subst j
    let e0 : Fin n:=⟨e.val,by simpa only [setLength_same] using e.isLt⟩
    have he : (⟨b,e⟩ : OriginalGramEdge (setLength l b n))=
        ⟨b,⟨e0.val,by simpa only [setLength_same] using e0.isLt⟩⟩ := rfl
    rw [he,openCleanOldEdge_selected]
    exact openCleanOldSlots_selected_gram τ l s b L e0 w
  · let e0 : Fin (l j):=⟨e.val,by simpa only [setLength_other l b j n hj] using e.isLt⟩
    have he : (⟨j,e⟩ : OriginalGramEdge (setLength l b n))=
        ⟨j,⟨e0.val,by simpa only [setLength_other l b j n hj] using e0.isLt⟩⟩ := rfl
    rw [he,openCleanOldEdge_other l b L j hj]
    exact openCleanOldSlots_other_gram τ l s b L j hj e0 w

omit [Fintype I] in
theorem openClean_cleanGramPartner_iff (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
    (a d : OriginalGramEdge (setLength l b n)) :
    CleanGramPartner τ (setLength l b (n+2)) s (openCleanRaw τ l s b L side π P)
      (openCleanOldEdge l b L a) (openCleanOldEdge l b L d)↔
    CleanGramPartner τ (setLength l b n) s (rawPairingEquiv τ l s b n P) a d :=
  cleanGramPartner_transport_iff τ _ _ s _ _ (openCleanOldSlots τ l s b L)
    (openCleanOldEdge l b L) (openCleanOldSlots_edge τ l s b L)
    (openCleanOldSlots_mate τ l s b L side π P) a d

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_edge_partition` -/

section

/-! Every original Gram edge of a same-copy open insertion is uniquely
old or one of the two genuine fresh edges, including terminal gaps.
This partition has no generated support or clean-carrier premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
variable {I : Type} [Fintype I] {n : ℕ}

noncomputable def openCleanFreshEdge (l : I → ℕ) (b : I) (L : FiniteOpenDoubleGap.Layout n)
    (j : Fin 2) : OriginalGramEdge (setLength l b (n+2)) :=
  ⟨b,⟨(FiniteOpenDoubleGap.edgeEquiv L (.inr j)).val,by
    simpa only [setLength_same] using (FiniteOpenDoubleGap.edgeEquiv L (.inr j)).isLt⟩⟩

omit [Fintype I] in
theorem openCleanFreshEdge_injective (l : I → ℕ) (b : I) (L : FiniteOpenDoubleGap.Layout n) :
    Function.Injective (openCleanFreshEdge l b L) := by
  intro j i he
  have hi : FiniteOpenDoubleGap.edgeEquiv L (.inr j)=FiniteOpenDoubleGap.edgeEquiv L (.inr i):=
    Fin.ext (congrArg (fun a : OriginalGramEdge (setLength l b (n+2)) => a.2.val) he)
  exact Sum.inr.inj ((FiniteOpenDoubleGap.edgeEquiv L).injective hi)

omit [Fintype I] in
theorem openCleanOldEdge_ne_fresh (l : I → ℕ) (b : I) (L : FiniteOpenDoubleGap.Layout n)
    (a : OriginalGramEdge (setLength l b n)) (j : Fin 2) :
    openCleanOldEdge l b L a≠openCleanFreshEdge l b L j := by
  intro he
  have hc : a.1=b:=congrArg Sigma.fst he
  rcases a with ⟨i,e⟩
  change i=b at hc
  subst i
  let e0 : Fin n:=⟨e.val,by simpa only [setLength_same] using e.isLt⟩
  have ha : (⟨b,e⟩ : OriginalGramEdge (setLength l b n))=
      ⟨b,⟨e0.val,by simpa only [setLength_same] using e0.isLt⟩⟩ := rfl
  rw [ha,openCleanOldEdge_selected] at he
  have hi : FiniteOpenDoubleGap.edgeEquiv L (.inl e0)=FiniteOpenDoubleGap.edgeEquiv L (.inr j):=
    Fin.ext (congrArg (fun a : OriginalGramEdge (setLength l b (n+2)) => a.2.val) he)
  have hh:=(FiniteOpenDoubleGap.edgeEquiv L).injective hi
  cases hh

omit [Fintype I] in
theorem openCleanEdgeSum_injective (l : I → ℕ) (b : I) (L : FiniteOpenDoubleGap.Layout n) :
    Function.Injective (Sum.elim (openCleanOldEdge l b L) (openCleanFreshEdge l b L)) := by
  intro x y he
  cases x with
  | inl a => cases y with
    | inl d => exact congrArg Sum.inl ((openCleanOldEdge l b L).injective he)
    | inr j => exact (openCleanOldEdge_ne_fresh l b L a j he).elim
  | inr j => cases y with
    | inl a => exact (openCleanOldEdge_ne_fresh l b L a j he.symm).elim
    | inr i => exact congrArg Sum.inr (openCleanFreshEdge_injective l b L he)

omit [Fintype I] in
theorem openCleanEdgeSum_surjective (l : I → ℕ) (b : I) (L : FiniteOpenDoubleGap.Layout n) :
    Function.Surjective (Sum.elim (openCleanOldEdge l b L) (openCleanFreshEdge l b L)) := by
  rintro ⟨j,z⟩
  by_cases hj : j=b
  · subst j
    let z0 : Fin (n+2):=⟨z.val,by simpa only [setLength_same] using z.isLt⟩
    obtain ⟨x,hx⟩:=(FiniteOpenDoubleGap.edgeEquiv L).surjective z0
    cases x with
    | inl e =>
      refine ⟨.inl ⟨b,⟨e.val,by simpa only [setLength_same] using e.isLt⟩⟩,?_⟩
      change openCleanOldEdge l b L ⟨b,_⟩=⟨b,z⟩
      rw [openCleanOldEdge_selected]
      exact congrArg (Sigma.mk b) (Fin.ext (congrArg (fun v : Fin (n+2) => v.val) hx))
    | inr i =>
      refine ⟨.inr i,?_⟩
      change openCleanFreshEdge l b L i=⟨b,z⟩
      exact congrArg (Sigma.mk b) (Fin.ext (congrArg (fun v : Fin (n+2) => v.val) hx))
  · let e : Fin (l j):=⟨z.val,by simpa only [setLength_other l b j (n+2) hj] using z.isLt⟩
    refine ⟨.inl ⟨j,⟨e.val,by simpa only [setLength_other l b j n hj] using e.isLt⟩⟩,?_⟩
    exact openCleanOldEdge_other l b L j hj e

noncomputable def openCleanOriginalEdgeEquiv (l : I → ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) :
    OriginalGramEdge (setLength l b n) ⊕ Fin 2 ≃ OriginalGramEdge (setLength l b (n+2)) :=
  Equiv.ofBijective (Sum.elim (openCleanOldEdge l b L) (openCleanFreshEdge l b L))
    ⟨openCleanEdgeSum_injective l b L,openCleanEdgeSum_surjective l b L⟩

omit [Fintype I] in
@[simp] theorem openCleanOriginalEdgeEquiv_old (l : I → ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (a : OriginalGramEdge (setLength l b n)) :
    openCleanOriginalEdgeEquiv l b L (.inl a)=openCleanOldEdge l b L a := rfl
omit [Fintype I] in
@[simp] theorem openCleanOriginalEdgeEquiv_new (l : I → ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (j : Fin 2) :
    openCleanOriginalEdgeEquiv l b L (.inr j)=openCleanFreshEdge l b L j := rfl

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_carrier` -/

section

/-! Complete actual clean-edge carrier of a same-copy OPEN insertion.
Both fresh original edges form a genuine cell; old/fresh mixed partners
are impossible, and every retained cell is read without a kernel premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}

noncomputable def openCleanNewSlots (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) :
    GramWickSlot 2 ↪ GlobalSlots (sectorDegree τ (setLength l b (n+2)) s) :=
  Function.Embedding.inr.trans (openCleanSlotEquiv τ l s b L).toEmbedding

omit [Fintype I] in
theorem openCleanOldSlots_ne_new (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n)
    (z : GlobalSlots (sectorDegree τ (setLength l b n) s)) (v : GramWickSlot 2) :
    openCleanOldSlots τ l s b L z≠openCleanNewSlots τ l s b L v := by
  intro he
  change openCleanSlotEquiv τ l s b L (.inl ((slotEquiv τ l s b n).symm z))=
    openCleanSlotEquiv τ l s b L (.inr v) at he
  have hh:=(openCleanSlotEquiv τ l s b L).injective he
  cases hh

omit [Fintype I] in
theorem openCleanNewSlots_state (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2 → Fin 2) (j t u : Fin 2) :
    openCleanNewSlots τ l s b L (gramCorePathNewSlotEquiv side ((j,t),u))=
      gramEdgeSlot τ (setLength l b (n+2)) s (openCleanFreshEdge l b L j) u
        (gramCorePathSidePerm (side j) t) := by
  rw [gramCorePathNewSlotEquiv_apply]
  generalize gramCorePathSidePerm (side j) t = v
  fin_cases v <;> fin_cases u <;> rfl

section Carrier
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)
  (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv τ l s b n P
local notation "Q" => openCleanRaw τ l s b L side π P

omit [Fintype I] in
theorem openClean_old_fresh_partner_false (a : OriginalGramEdge low) (j : Fin 2) :
    ¬CleanGramPartner τ up s Q (openCleanOldEdge l b L a) (openCleanFreshEdge l b L j) := by
  rintro ⟨hne,σ,η,h⟩
  let t:=(gramCorePathSidePerm (side j)).symm (η 0)
  have hf:=openCleanNewSlots_state τ l s b L side j t (σ 0)
  dsimp only [t] at hf
  rw [Equiv.apply_symm_apply] at hf
  have hm : openCleanOldSlots τ l s b L ((P₀).val (gramEdgeSlot τ low s a 0 0))=
      gramEdgeSlot τ up s (openCleanFreshEdge l b L j) (σ 0) (η 0) := by
    calc
      openCleanOldSlots τ l s b L ((P₀).val (gramEdgeSlot τ low s a 0 0))=
          (Q).val (openCleanOldSlots τ l s b L (gramEdgeSlot τ low s a 0 0)):=
        (openCleanOldSlots_mate τ l s b L side π P _).symm
      _=gramEdgeSlot τ up s (openCleanFreshEdge l b L j) (σ 0) (η 0):=by
        rw [openCleanOldSlots_edge]
        exact h 0 0
  exact openCleanOldSlots_ne_new τ l s b L _ _ (hm.trans hf.symm)

omit [Fintype I] in
theorem openClean_old_clean_iff (a : OriginalGramEdge low) :
    (∃d,CleanGramPartner τ up s Q (openCleanOldEdge l b L a) d)↔
      ∃d,CleanGramPartner τ low s P₀ a d := by
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨x,rfl⟩:=(openCleanOriginalEdgeEquiv l b L).surjective d
    cases x with
    | inl e=>
      change CleanGramPartner τ up s Q (openCleanOldEdge l b L a)
        (openCleanOldEdge l b L e) at hd
      exact ⟨e,(openClean_cleanGramPartner_iff τ l s b L side π P a e).mp hd⟩
    | inr j=>
      change CleanGramPartner τ up s Q (openCleanOldEdge l b L a)
        (openCleanFreshEdge l b L j) at hd
      exact (openClean_old_fresh_partner_false τ l s b L side π P a j hd).elim
  · rintro ⟨d,hd⟩
    exact ⟨openCleanOldEdge l b L d,
      (openClean_cleanGramPartner_iff τ l s b L side π P a d).mpr hd⟩

omit [Fintype I] in
theorem openClean_fresh_partner :
    CleanGramPartner τ up s Q (openCleanFreshEdge l b L 0) (openCleanFreshEdge l b L 1) := by
  refine ⟨fun he=>(show (0 : Fin 2)≠1 by decide) (openCleanFreshEdge_injective l b L he),
    π,(gramCorePathSidePerm (side 0)).symm.trans (gramCorePathSidePerm (side 1)),?_⟩
  intro u t
  let t₀:=(gramCorePathSidePerm (side 0)).symm t
  have hm : (Q).val (openCleanNewSlots τ l s b L (gramCorePathNewSlotEquiv side ((0,t₀),u)))=
      openCleanNewSlots τ l s b L (gramCorePathNewSlotEquiv side ((1,t₀),π u)) := by
    have hh:=openCleanRaw_new τ l s b L side π P
      (gramCorePathNewSlotEquiv side ((0,t₀),u))
    rw [gramCorePathNewRawPairing_apply] at hh
    simp only [gramCorePathNewMate,ite_true] at hh
    exact hh
  rw [openCleanNewSlots_state,openCleanNewSlots_state] at hm
  dsimp only [t₀] at hm
  rw [Equiv.apply_symm_apply] at hm
  exact hm

noncomputable def openCleanEdgeCarrierForward : CleanGramEdge τ low s P₀⊕Fin 2→ CleanGramEdge τ up s Q
  | .inl a=>⟨openCleanOldEdge l b L a.val,(openClean_old_clean_iff τ l s b L side π P a.val).mpr a.property⟩
  | .inr j=>⟨openCleanFreshEdge l b L j,by
      fin_cases j
      · change ∃d,CleanGramPartner τ up s Q (openCleanFreshEdge l b L 0) d
        exact ⟨_,openClean_fresh_partner τ l s b L side π P⟩
      · change ∃d,CleanGramPartner τ up s Q (openCleanFreshEdge l b L 1) d
        exact ⟨_,CleanGramPartner.symm τ up s Q (openClean_fresh_partner τ l s b L side π P)⟩⟩

omit [Fintype I] in
theorem openCleanEdgeCarrierForward_injective : Function.Injective (openCleanEdgeCarrierForward τ l s b L side π P) := by
  intro x y he
  have hv:=congrArg Subtype.val he
  cases x with
  | inl a=>
    cases y with
    | inl d=>
      exact congrArg Sum.inl (Subtype.ext ((openCleanOldEdge l b L).injective hv))
    | inr j=>exact (openCleanOldEdge_ne_fresh l b L a.val j hv).elim
  | inr j=>
    cases y with
    | inl a=>exact (openCleanOldEdge_ne_fresh l b L a.val j hv.symm).elim
    | inr i=>exact congrArg Sum.inr (openCleanFreshEdge_injective l b L hv)

omit [Fintype I] in
theorem openCleanEdgeCarrierForward_surjective : Function.Surjective (openCleanEdgeCarrierForward τ l s b L side π P) := by
  intro a
  obtain ⟨x,hx⟩:=(openCleanOriginalEdgeEquiv l b L).surjective a.val
  cases x with
  | inl e=>
    have he : openCleanOldEdge l b L e=a.val:=hx
    have hc : ∃d,CleanGramPartner τ up s Q (openCleanOldEdge l b L e) d:=by rw [he];exact a.property
    refine ⟨.inl ⟨e,(openClean_old_clean_iff τ l s b L side π P e).mp hc⟩,Subtype.ext he⟩
  | inr j=>exact ⟨.inr j,Subtype.ext hx⟩

noncomputable def openCleanEdgeCarrierEquiv : CleanGramEdge τ low s P₀⊕Fin 2≃CleanGramEdge τ up s Q:=
  Equiv.ofBijective (openCleanEdgeCarrierForward τ l s b L side π P)
    ⟨openCleanEdgeCarrierForward_injective τ l s b L side π P,
      openCleanEdgeCarrierForward_surjective τ l s b L side π P⟩
end Carrier
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_cell_data` -/

section

/-! Actual mate and both computed cell permutations across the full
same-copy OPEN clean carrier. The sorted construction contributes its
one true port permutation and no independent receiver orientation. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}
section Data
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)
  (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2 → Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv τ l s b n P
local notation "Q" => openCleanRaw τ l s b L side π P
local notation "E" => openCleanEdgeCarrierEquiv τ l s b L side π P

omit [Fintype I] in
@[simp] theorem openCleanEdgeCarrier_mate_old (a : CleanGramEdge τ low s P₀) :
    cleanGramEdgeMate τ up s Q (E (.inl a))=E (.inl (cleanGramEdgeMate τ low s P₀ a)) := by
  apply Subtype.ext
  exact CleanGramPartner.unique τ up s Q
    (cleanGramEdgeMate_relation τ up s Q (E (.inl a)))
    ((openClean_cleanGramPartner_iff τ l s b L side π P a.val
      (cleanGramEdgeMate τ low s P₀ a).val).mpr (cleanGramEdgeMate_relation τ low s P₀ a))

omit [Fintype I] in
@[simp] theorem openCleanEdgeCarrier_mate_fresh (j : Fin 2) :
    cleanGramEdgeMate τ up s Q (E (.inr j))=E (.inr j.rev) := by
  apply Subtype.ext
  fin_cases j
  · change (cleanGramEdgeMate τ up s Q (E (.inr 0))).val=openCleanFreshEdge l b L 1
    exact CleanGramPartner.unique τ up s Q
      (cleanGramEdgeMate_relation τ up s Q (E (.inr 0)))
      (openClean_fresh_partner τ l s b L side π P)
  · change (cleanGramEdgeMate τ up s Q (E (.inr 1))).val=openCleanFreshEdge l b L 0
    exact CleanGramPartner.unique τ up s Q
      (cleanGramEdgeMate_relation τ up s Q (E (.inr 1)))
      (CleanGramPartner.symm τ up s Q (openClean_fresh_partner τ l s b L side π P))

omit [Fintype I] in
theorem openCleanEdgeCarrier_data_old (a : CleanGramEdge τ low s P₀) :
    cleanGramCellData τ up s Q (E (.inl a))=cleanGramCellData τ low s P₀ a := by
  have hm (u t : Fin 2) : (Q).val (gramEdgeSlot τ up s (E (.inl a)).val u t)=
      gramEdgeSlot τ up s (E (.inl (cleanGramEdgeMate τ low s P₀ a))).val
        ((cleanGramCellData τ low s P₀ a).1 u) ((cleanGramCellData τ low s P₀ a).2 t) := by
    change (Q).val (gramEdgeSlot τ up s (openCleanOldEdge l b L a.val) u t)=_
    rw [←openCleanOldSlots_edge,openCleanOldSlots_mate,cleanGramCellData_spec,openCleanOldSlots_edge]
    rfl
  have hdata:=cleanGramPartner_data_unique τ up s Q (E (.inl a)).val
    (cleanGramEdgeMate τ up s Q (E (.inl a))).val
    (E (.inl (cleanGramEdgeMate τ low s P₀ a))).val
    (cleanGramCellData τ up s Q (E (.inl a))).1 (cleanGramCellData τ up s Q (E (.inl a))).2
    (cleanGramCellData τ low s P₀ a).1 (cleanGramCellData τ low s P₀ a).2
    (cleanGramCellData_spec τ up s Q (E (.inl a))) hm
  exact Prod.ext hdata.2.1 hdata.2.2

omit [Fintype I] in
theorem openCleanEdgeCarrier_fresh_mates (u t : Fin 2) :
    (Q).val (gramEdgeSlot τ up s (openCleanFreshEdge l b L 0) u t)=
      gramEdgeSlot τ up s (openCleanFreshEdge l b L 1) (π u)
        (((gramCorePathSidePerm (side 0)).symm.trans (gramCorePathSidePerm (side 1))) t) := by
  let t₀:=(gramCorePathSidePerm (side 0)).symm t
  have hm : (Q).val (openCleanNewSlots τ l s b L (gramCorePathNewSlotEquiv side ((0,t₀),u)))=
      openCleanNewSlots τ l s b L (gramCorePathNewSlotEquiv side ((1,t₀),π u)) := by
    have hh:=openCleanRaw_new τ l s b L side π P
      (gramCorePathNewSlotEquiv side ((0,t₀),u))
    rw [gramCorePathNewRawPairing_apply] at hh
    simp only [gramCorePathNewMate,ite_true] at hh
    exact hh
  rw [openCleanNewSlots_state,openCleanNewSlots_state] at hm
  dsimp only [t₀] at hm
  rw [Equiv.apply_symm_apply] at hm
  exact hm

omit [Fintype I] in
theorem openCleanEdgeCarrier_data_fresh_zero :
    cleanGramCellData τ up s Q (E (.inr 0))=
      (π,(gramCorePathSidePerm (side 0)).symm.trans (gramCorePathSidePerm (side 1))) := by
  have hd:=cleanGramPartner_data_unique τ up s Q (E (.inr 0)).val
    (cleanGramEdgeMate τ up s Q (E (.inr 0))).val (openCleanFreshEdge l b L 1)
    (cleanGramCellData τ up s Q (E (.inr 0))).1 (cleanGramCellData τ up s Q (E (.inr 0))).2
    π ((gramCorePathSidePerm (side 0)).symm.trans (gramCorePathSidePerm (side 1)))
    (cleanGramCellData_spec τ up s Q (E (.inr 0)))
    (openCleanEdgeCarrier_fresh_mates τ l s b L side π P)
  exact Prod.ext hd.2.1 hd.2.2
end Data
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_signed_weight` -/

section

/-! Exact actual signed finite-label weight of a genuine open clean cell.
The full independent label equivalence is used before any absolute value;
all original output/root-circle weights remain on the old actual word. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n d m : ℕ}
section Weight
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P)

include hP in
theorem openClean_signed_root_label_sum
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) :
    (∑X : GeneratedLabels τ (setLength l b (n+2)) s (openCleanRaw τ l s b B.layout B.side π P) d m,
      ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))=
    ((m : ℝ)*(d.descFactorial 2 : ℝ))*
      (∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c))))) := by
  let E:=openCleanGeneratedLabelProductEquiv τ l s b B π P hP (d:=d) (m:=m)
  let f : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m×
      (Fin m×(Fin 2↪Fin d))→ℝ := fun X=>
    ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.1.circle (Quotient.mk _ (.inr (.inr c))))
  have he:=E.sum_comp f
  have hpoint (X : GeneratedLabels τ (setLength l b (n+2)) s
      (openCleanRaw τ l s b B.layout B.side π P) d m) : f (E X)=
      ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))) := by
    apply Finset.prod_congr rfl
    intro c _
    rw [openCleanGeneratedLabels_output_circle]
  simp_rw [hpoint] at he
  rw [he,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  simp only [f,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_embedding_eq,Nat.cast_mul]

include hP in
theorem openClean_normalized_signed_root_label_sum
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) (N : ℕ) :
    (∑X : GeneratedLabels τ (setLength l b (n+2)) s (openCleanRaw τ l s b B.layout B.side π P) d m,
      ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
        (d : ℝ)⁻¹^(2*(N+2))=
    ((m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
      ((∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*N)) := by
  rw [openClean_signed_root_label_sum τ l s b B π P hP kind,Nat.mul_add,pow_add]
  ring

include hP in
theorem openClean_normalized_signed_sum_orientations
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) (N : ℕ) :
    (∑π : Equiv.Perm (Fin 2),
      (∑X : GeneratedLabels τ (setLength l b (n+2)) s (openCleanRaw τ l s b B.layout B.side π P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*(N+2)))=
    ((2 : ℝ)*(m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4)*
      ((∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*N)) := by
  simp only [openClean_normalized_signed_root_label_sum τ l s b B _ P hP kind N,
    Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    show Nat.factorial 2=2 from rfl,nsmul_eq_mul,Nat.cast_ofNat]
  ring

include hP in
theorem openClean_normalized_signed_sum_eq_featureScale
    (kind : I→ VerticalDiagonalMixedRootWick.RootKind d) (N : ℕ) (hd : 0< d)
    {γ : ℝ} (hcal : 2*((m : ℝ)/(d : ℝ)^2)=γ) :
    (∑π : Equiv.Perm (Fin 2),
      (∑X : GeneratedLabels τ (setLength l b (n+2)) s (openCleanRaw τ l s b B.layout B.side π P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*(N+2)))=
    (gramFiniteFeatureScale d*γ)*
      ((∑X : GeneratedLabels τ (setLength l b n) s (rawPairingEquiv τ l s b n P) d m,
        ∏c : I,schurSourceProjectedRootWeight (kind c) (s c) (X.circle (Quotient.mk _ (.inr (.inr c)))))*
          (d : ℝ)⁻¹^(2*N)) := by
  rw [openClean_normalized_signed_sum_orientations τ l s b B P hP kind N]
  have hd0 : (d : ℝ)≠0 := by exact_mod_cast hd.ne'
  have hdesc : d.descFactorial 2=d*(d-1) := by
    simp only [show 2=1+1 from rfl,Nat.descFactorial_succ,Nat.descFactorial_zero,
      mul_one,Nat.sub_zero]
    rw [Nat.mul_comm]
  have hf : (2 : ℝ)*(m : ℝ)*(d.descFactorial 2 : ℝ)*(d : ℝ)⁻¹^4=gramFiniteFeatureScale d*γ := by
    rw [hdesc,Nat.cast_mul,Nat.cast_sub (by omega : 1≤ d),Nat.cast_one,←hcal]
    unfold gramFiniteFeatureScale
    field_simp [hd0]
  rw [hf]

end Weight
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_slot_rows` -/

section

/-! Literal physical old/fresh coproduct and original slot rows for a
same-copy OPEN insertion, including terminal gaps. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n : ℕ}
section Rows
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)

omit [Fintype I] in
theorem openClean_oldRowMap_injective : Function.Injective (openCleanOldRowMap τ l b B):=by
  intro v w h
  exact Sum.inl.inj ((openCleanPhysicalRowEquiv τ l b B).injective h)
omit [Fintype I] in
theorem openClean_freshRow_injective : Function.Injective (openCleanFreshRow τ l b B):=by
  intro v w h
  exact Sum.inr.inj ((openCleanPhysicalRowEquiv τ l b B).injective h)
omit [Fintype I] in
theorem openClean_oldRowMap_ne_fresh (v : Row τ low) (j : Fin 2) :
    openCleanOldRowMap τ l b B v≠openCleanFreshRow τ l b B j:=by
  intro h
  have he:=(openCleanPhysicalRowEquiv τ l b B).injective h
  cases he

omit [Fintype I] in
theorem openClean_old_slot_row_selected (j u : Fin 2) :
    factorRow τ up (openCleanSlotEquiv τ l s b B.layout
      (.inl (StationaryGramSource.OpenClean.endpointSlot (retainedDegree τ l s b) (B.endpoint j) u))).1=
      openCleanFreshRow τ l b B j:=by
  change factorRow τ up (slotEquiv τ l s b (n+2)
    (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree τ l s b) B.layout
      (.inl (StationaryGramSource.OpenClean.endpointSlot (retainedDegree τ l s b) (B.endpoint j) u)))).1=_
  rw [←slotRow_chart,StationaryGramSource.OpenClean.cleanSlotRow_selected]
  rfl

omit [Fintype I] in
theorem openClean_old_slot_row_not_selected
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree τ l s b) n))
    (hz : ¬StationaryGramSource.OpenClean.SelectedSlot (retainedDegree τ l s b) B z) :
    factorRow τ up (openCleanSlotEquiv τ l s b B.layout (.inl z)).1=
      openCleanOldRowMap τ l b B (factorRow τ low (slotEquiv τ l s b n z).1):=by
  change factorRow τ up (slotEquiv τ l s b (n+2)
    (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree τ l s b) B.layout (.inl z))).1=_
  rw [←slotRow_chart,StationaryGramSource.OpenClean.cleanSlotRow_not_selected
    (retainedDegree τ l s b) (retainedAttachment τ l b) B z hz,←slotRow_chart]
  simp only [openCleanOldRowMap,openCleanPhysicalRowEquiv,Equiv.trans_apply,
    Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply,StationaryGramSource.OpenClean.rowEquiv_old]

omit [Fintype I] in
theorem openClean_new_slot_row_state (j t u : Fin 2) :
    factorRow τ up (openCleanNewSlots τ l s b B.layout (gramCorePathNewSlotEquiv B.side ((j,t),u))).1=
      if t=0 then openCleanOldRowMap τ l b B
        (factorRow τ low (slotEquiv τ l s b n
          (StationaryGramSource.OpenClean.endpointSlot (retainedDegree τ l s b) (B.endpoint j) u)).1)
      else openCleanFreshRow τ l b B j:=by
  change factorRow τ up (slotEquiv τ l s b (n+2)
    (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree τ l s b) B.layout
      (.inr (gramCorePathNewSlotEquiv B.side ((j,t),u))))).1=_
  rw [←slotRow_chart,StationaryGramSource.OpenClean.cleanSlotRow_new]
  by_cases ht : t=0
  · rw [ite_eq_left ht,ite_eq_left ht,←slotRow_chart,StationaryGramSource.OpenClean.factorRow_endpoint]
    simp only [openCleanOldRowMap,openCleanPhysicalRowEquiv,Equiv.trans_apply,
      Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply,StationaryGramSource.OpenClean.rowEquiv_old]
  · rw [ite_eq_right ht,ite_eq_right ht]
    rfl
end Rows
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `clean_row_fibers` -/

section

/-! Every actual generated row fiber of the OPEN clean insertion is
computed from its full original source chart. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
variable {I : Type} [Fintype I] {n : ℕ}

noncomputable def openCleanRowFiberChartEquiv (τ : I→ FramedShape) (l : I→ℕ)
    (s : I→ Fin 2) (b : I) (N : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) N)
    (v : StationaryGramSource.PhysicalRow (RetainedRow τ l b) N) :
    StationaryGramSource.OpenClean.RowFiber (retainedDegree τ l s b) (retainedAttachment τ l b) P v≃
      {w : Row τ (setLength l b N) //
        (rowSetoid τ (setLength l b N) s (rawPairingEquiv τ l s b N P)).r w (rowEquiv τ l b N v)}:=
  Equiv.subtypeEquiv (rowEquiv τ l b N) (fun w=>rowSetoid_chart_iff τ l s b N P w v)

section Inserted
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree τ l s b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree τ l s b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "Q₀" => StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree τ l s b) B.layout B.side π P
local notation "Q" => openCleanRaw τ l s b B.layout B.side π P
include hP

omit [Fintype I] in
theorem openClean_old_rowFiber_card (v : Row τ low) :
    Nat.card {w : Row τ up // (rowSetoid τ up s Q).r w (openCleanOldRowMap τ l b B v)}=
      Nat.card {w : Row τ low // (rowSetoid τ low s (rawPairingEquiv τ l s b n P)).r w v}:=by
  unfold openCleanRaw
  let z:=(rowEquiv τ l b n).symm v
  have hu:=Nat.card_congr (openCleanRowFiberChartEquiv τ l s b (n+2) Q₀
    (StationaryGramSource.OpenClean.rowEquiv B (.inl z)))
  have hl:=Nat.card_congr (openCleanRowFiberChartEquiv τ l s b n P z)
  have hf:=StationaryGramSource.OpenClean.oldRowFiber_card (retainedDegree τ l s b)
    (retainedAttachment τ l b) B π P hP z
  simpa only [z,openCleanRaw,openCleanOldRowMap,openCleanPhysicalRowEquiv,
    Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.apply_symm_apply] using hu.symm.trans (hf.trans hl)

omit [Fintype I] in
theorem openClean_fresh_rowFiber_card (j : Fin 2) :
    Nat.card {w : Row τ up // (rowSetoid τ up s Q).r w (openCleanFreshRow τ l b B j)}=2:=by
  unfold openCleanRaw
  have hu:=Nat.card_congr (openCleanRowFiberChartEquiv τ l s b (n+2) Q₀
    (StationaryGramSource.OpenClean.rowEquiv B (.inr j)))
  have hf:=StationaryGramSource.OpenClean.freshRowFiber_card (retainedDegree τ l s b)
    (retainedAttachment τ l b) B π P hP j
  simpa only [openCleanRaw,openCleanFreshRow,openCleanPhysicalRowEquiv,
    Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,Equiv.refl_apply] using hu.symm.trans hf
end Inserted
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
