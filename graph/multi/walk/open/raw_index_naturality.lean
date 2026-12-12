import graph.multi.walk.gap_no_leading
import graph.multi.walk.open.clean_slot_rows
import graph.multi.walk.open.clean_extrema
import graph.multi.walk.clean.open_outward_rebuild
import graph.multi.walk.clean.edge_cast_algebra
import graph.multi.walk.open.clean
import graph.multi.walk.clean.open_writer_reader_sort
import graph.finite.open.layout_length_cast

/-!
# Raw index naturality

This module collects the following parts, each in its own section:

- `reference_naturality`: OPEN insertion is independent of the selected copy's unused reference length. Actual low/up length equalities transport the full original raw matching; no retained-source type or chart is reconstructi
- `reference_clean_transport`: Literal reference transport of retained OPEN clean cells. The maps are only equality casts of actual raw pairings and complete ALL labels.
- `reference_labels`: The complete pendant ALL-label map is natural under genuine OPEN reference change and lower raw normalization. Every upper class has a retained representative; no fresh-class label choices are added.
- `reference_state_transport`: Literal index and normalization transport of the full OPEN primitive state. Only actual copy/width/boundary equalities are eliminated.
- `old_edge_index_naturality`: Original retained edges commute with proved copy, width and reference casts. The insertion layout is always the actual computed layout.
- `raw_index_naturality`: Literal OPEN naturality also transports proved copy and width equalities.
-/

/-! ## `reference_naturality` -/

section

/-! OPEN insertion is independent of the selected copy's unused reference
length. Actual low/up length equalities transport the full original raw
matching; no retained-source type or chart is reconstruction data. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary
  (setLength openCleanOldEdge openCleanOldEdgeFiber openCleanFreshEdge)
variable {F I : Type} [Fintype I] {n : ℕ}

private theorem slot_ext {d : F→ℕ} (x y : GlobalSlots d)
    (hf : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨f,u⟩
  rcases y with ⟨g,v⟩
  change f=g at hf
  subst g
  have hu : u=v:=Fin.ext hv
  subst v
  rfl

omit [Fintype I] in
private theorem edge_ext {l : I→ℕ} (x y : Edge l)
    (hc : x.1=y.1) (hv : x.2.val=y.2.val) : x=y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  change i=j at hc
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hv)

omit [Fintype I] in
private theorem source_or_gram (r : F→ℕ) (l : I→ℕ) (z : GlobalSlots (degree r l)) :
    (∃f,∃u : Fin (r f),z=⟨.inl f,u⟩)∨
      ∃a : Edge l,∃u t : Fin 2,z=gramSlot r l a u t := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f=>
    change Fin (r f) at v
    exact .inl ⟨f,v,rfl⟩
  | inr x=>
    rcases x with ⟨j,e,w⟩
    change Fin 1 at v
    have hv : v=0:=Subsingleton.elim _ _
    subst v
    let u : Fin 2:=⟨w.val%2,Nat.mod_lt _ (by omega)⟩
    let t : Fin 2:=⟨w.val/2,by have hw:=w.isLt;omega⟩
    refine .inr ⟨⟨j,e⟩,u,t,?_⟩
    apply slot_ext
    · have hw : w=(⟨u.val+2*t.val,by have hu:=u.isLt;have ht:=t.isLt;omega⟩ : Fin 4):=by
        apply Fin.ext
        dsimp only [u,t]
        omega
      exact congrArg (fun a : Fin 4=>(Sum.inr ⟨j,(e,a)⟩ : Factor F I l)) hw
    · rfl

omit [Fintype I] in
theorem oldSlots_source (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (f : F) (u : Fin (r f)) :
    oldSlots r l b L ⟨.inl f,u⟩=⟨.inl f,u⟩ := by
  have hz : slotEquiv r l b n
      (⟨.inl (.inl f),u⟩ : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) n))=
        (⟨.inl f,u⟩ : GlobalSlots (degree r (setLength l b n))):=rfl
  have hs:=StationaryGramSource.OpenClean.cleanSlotEquiv_source (retainedDegree r l b) L (.inl f) u
  exact (congrArg (oldSlots r l b L) hz).symm.trans
    ((oldSlots_chart r l b L ⟨.inl (.inl f),u⟩).trans
      ((congrArg (slotEquiv r l b (n+2)) hs).trans rfl))

omit [Fintype I] in
theorem oldEdge_reference_cast (l k : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n)
    (hlow : setLength l b n=setLength k b n)
    (hup : setLength l b (n+2)=setLength k b (n+2))
    (a : Edge (setLength l b n)) :
    edgeLengthCast hup (openCleanOldEdge l b L a)=
      openCleanOldEdge k b L (edgeLengthCast hlow a) := by
  apply edge_ext
  · rw [edgeLengthCast_copy]
    change a.1=(edgeLengthCast hlow a).1
    rw [edgeLengthCast_copy]
  · rw [edgeLengthCast_position]
    rcases a with ⟨j,e⟩
    change (openCleanOldEdgeFiber l b L j e).val=
      (openCleanOldEdgeFiber k b L j (finCongr (congrFun hlow j) e)).val
    by_cases hj : j=b
    · subst j
      simp only [openCleanOldEdgeFiber
        ]
      rfl
    · simp only [openCleanOldEdgeFiber,dite_eq_right hj,Equiv.toEmbedding_apply]
      rfl

omit [Fintype I] in
private theorem freshEdge_reference_cast (l k : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n)
    (hup : setLength l b (n+2)=setLength k b (n+2)) (j : Fin 2) :
    edgeLengthCast hup (openCleanFreshEdge l b L j)=openCleanFreshEdge k b L j := by
  apply edge_ext
  · rw [edgeLengthCast_copy]
    rfl
  · rw [edgeLengthCast_position]
    rfl

omit [Fintype I] in
private theorem oldSlots_reference_cast (r : F→ℕ) (l k : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n)
    (hlow : setLength l b n=setLength k b n)
    (hup : setLength l b (n+2)=setLength k b (n+2))
    (z : GlobalSlots (degree r (setLength l b n))) :
    slotLengthCast r hup (oldSlots r l b L z)=
      oldSlots r k b L (slotLengthCast r hlow z) := by
  rcases source_or_gram r _ z with ⟨f,u,rfl⟩|⟨a,u,t,rfl⟩
  · rw [oldSlots_source,slotLengthCast_source,slotLengthCast_source,oldSlots_source]
  · rw [oldSlots_gramSlot,slotLengthCast_gramSlot,slotLengthCast_gramSlot,oldSlots_gramSlot]
    exact congrArg (fun a=>gramSlot r (setLength k b (n+2)) a u t)
      (oldEdge_reference_cast l k b L hlow hup a)

omit [Fintype I] in
private theorem newSlots_reference_cast (r : F→ℕ) (l k : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n)
    (hup : setLength l b (n+2)=setLength k b (n+2)) (z : GramWickSlot 2) :
    slotLengthCast r hup (cleanNewSlots r l b L z)=cleanNewSlots r k b L z := by
  let side : Fin 2→ Fin 2:=fun _=>0
  obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩:=(gramCorePathNewSlotEquiv side).surjective z
  rw [cleanNewSlots_state,slotLengthCast_gramSlot,cleanNewSlots_state]
  exact congrArg (fun a=>gramSlot r (setLength k b (n+2)) a u
    (gramCorePathSidePerm (side j) t)) (freshEdge_reference_cast l k b L hup j)

private noncomputable def slotPartitionEquiv (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) :
    GlobalSlots (degree r (setLength l b n))⊕GramWickSlot 2≃
      GlobalSlots (degree r (setLength l b (n+2))):=
  (Equiv.sumCongr (slotEquiv r l b n).symm (Equiv.refl _)).trans
    ((StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree r l b) L).trans
      (slotEquiv r l b (n+2)))

omit [Fintype I] in
private theorem slotPartitionEquiv_old (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (z : GlobalSlots (degree r (setLength l b n))) :
    slotPartitionEquiv r l b L (.inl z)=oldSlots r l b L z:=rfl
omit [Fintype I] in
private theorem slotPartitionEquiv_new (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (z : GramWickSlot 2) :
    slotPartitionEquiv r l b L (.inr z)=cleanNewSlots r l b L z:=rfl

omit [Fintype I] in
private theorem newSlots_mate (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing r (setLength l b n)) (z : GramWickSlot 2) :
    (rawInsert r l b L side π P).val (cleanNewSlots r l b L z)=
      cleanNewSlots r l b L ((gramCorePathNewRawPairing side π).val z) := by
  change (rawPairingEquiv r l b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree r l b) L side π
      ((rawPairingEquiv r l b n).symm P))).val
        (slotEquiv r l b (n+2)
          (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree r l b) L (.inr z)))=_
  rw [rawPairingEquiv_mate,StationaryGramSource.OpenClean.cleanRawInsert_new]
  rfl

omit [Fintype I] in
/-- Reference lengths may differ at the selected copy. Only actual lower
and upper length equalities are transported, and all original mates agree. -/
theorem rawInsert_reference_natural (r : F→ℕ) (l k : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n)
    (hlow : setLength l b n=setLength k b n)
    (hup : setLength l b (n+2)=setLength k b (n+2))
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing r (setLength l b n)) :
    rawLengthCast r hup (rawInsert r l b L side π P)=
      rawInsert r k b L side π (rawLengthCast r hlow P) := by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨w,rfl⟩:=(slotLengthCast r hup).surjective z
  obtain ⟨x,rfl⟩:=(slotPartitionEquiv r l b L).surjective w
  cases x with
  | inl x=>
    rw [slotPartitionEquiv_old,rawLengthCast_mate,oldSlots_mate,
      oldSlots_reference_cast r l k b L hlow hup,
      oldSlots_reference_cast r l k b L hlow hup,
      oldSlots_mate,rawLengthCast_mate]
  | inr x=>
    rw [slotPartitionEquiv_new,rawLengthCast_mate,newSlots_mate,
      newSlots_reference_cast r l k b L hup,newSlots_reference_cast r l k b L hup,newSlots_mate]

end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `reference_clean_transport` -/

section

/-! Literal reference transport of retained OPEN clean cells. The maps
are only equality casts of actual raw pairings and complete ALL labels. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary
  (setLength openCleanOldEdge openCleanOldEdgeFiber)
variable {F R I : Type} [Fintype R] [Fintype I] {n : ℕ}

noncomputable def referenceCleanEquiv (r : F→ℕ) {l k : I→ℕ}
    (hl : l=k) {P : RawPairing r l} {Q : RawPairing r k}
    (hr : rawLengthCast r hl P=Q) : CleanEdge r l P≃CleanEdge r k Q:=
  (cleanEdgeLengthCast r hl P).trans (cleanEdgeRawEqEquiv r k hr)

noncomputable def referenceLabelsEquiv (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (hl : l=k) {P : RawPairing r l} {Q : RawPairing r k}
    (hr : rawLengthCast r hl P=Q) (N : ℕ) :
    CleanRunLabels r α l P N≃CleanRunLabels r α k Q N:=
  (cleanRunLabelsLengthCastEquiv r α hl P N).trans (cleanRunLabelsRawEqEquiv r α k hr N)

omit [Fintype I] in
theorem referenceCleanEquiv_val (r : F→ℕ) {l k : I→ℕ}
    (hl : l=k) {P : RawPairing r l} {Q : RawPairing r k}
    (hr : rawLengthCast r hl P=Q) (a : CleanEdge r l P) :
    (referenceCleanEquiv r hl hr a).val=edgeLengthCast hl a.val:=by
  cases hl
  cases hr
  rfl

theorem referenceLabelsEquiv_clean_apply (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (hl : l=k) {P : RawPairing r l} {Q : RawPairing r k}
    (hr : rawLengthCast r hl P=Q) {N : ℕ} (E : CleanRunLabels r α l P N)
    (a : CleanEdge r l P) :
    (referenceLabelsEquiv r α hl hr N E).val
      (Quotient.mk _ (referenceCleanEquiv r hl hr a))=E.val (Quotient.mk _ a):=by
  cases hl
  cases hr
  rfl

omit [Fintype I] in
private theorem reference_edge_ext {l : I→ℕ} {a d : Edge l}
    (hc : a.1=d.1) (hv : a.2.val=d.2.val) : a=d:=by
  rcases a with ⟨i,a⟩
  rcases d with ⟨j,d⟩
  change i=j at hc
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hv)

omit [Fintype I] in
private theorem oldSlots_reference_gram (r : F→ℕ) (l k : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n)
    (hlow : setLength l b n=setLength k b n)
    (hup : setLength l b (n+2)=setLength k b (n+2))
    (a : Edge (setLength l b n)) (u v : Fin 2) :
    slotLengthCast r hup (oldSlots r l b L (gramSlot r _ a u v))=
      oldSlots r k b L (slotLengthCast r hlow (gramSlot r _ a u v)):=by
  rw [oldSlots_gramSlot,slotLengthCast_gramSlot,slotLengthCast_gramSlot,oldSlots_gramSlot]
  exact congrArg (fun a=>gramSlot r (setLength k b (n+2)) a u v)
    (oldEdge_reference_cast l k b L hlow hup a)

omit [Fintype I] in
/-- Full retained original slots, including arbitrary source factors,
commute with the actual reference length casts. -/
theorem oldSlots_reference_natural (r : F→ℕ) (l k : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n)
    (hlow : setLength l b n=setLength k b n)
    (hup : setLength l b (n+2)=setLength k b (n+2))
    (z : GlobalSlots (degree r (setLength l b n))) :
    slotLengthCast r hup (oldSlots r l b L z)=oldSlots r k b L (slotLengthCast r hlow z):=by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f=>
    change Fin (r f) at v
    change slotLengthCast r hup (oldSlots r l b L ⟨.inl f,v⟩)=
      oldSlots r k b L (slotLengthCast r hlow ⟨.inl f,v⟩)
    rw [oldSlots_source,slotLengthCast_source,slotLengthCast_source,oldSlots_source]
  | inr f=>
    rcases f with ⟨j,e,w⟩
    change Fin 1 at v
    have hv : v=(0 : Fin 1):=Subsingleton.elim _ _
    subst v
    fin_cases w
    · exact oldSlots_reference_gram r l k b L hlow hup ⟨j,e⟩ 0 0
    · exact oldSlots_reference_gram r l k b L hlow hup ⟨j,e⟩ 1 0
    · exact oldSlots_reference_gram r l k b L hlow hup ⟨j,e⟩ 0 1
    · exact oldSlots_reference_gram r l k b L hlow hup ⟨j,e⟩ 1 1

omit [Fintype I] in
/-- Raw reference naturality also allows the genuine lower chart's raw
normalization equality, with no independent pairing supplied. -/
theorem rawInsert_reference_normalized (r : F→ℕ) (l k : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n)
    (hlow : setLength l b n=setLength k b n)
    (hup : setLength l b (n+2)=setLength k b (n+2))
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing r (setLength l b n)) (Q : RawPairing r (setLength k b n))
    (hr : rawLengthCast r hlow P=Q) :
    rawLengthCast r hup (rawInsert r l b L side π P)=rawInsert r k b L side π Q:=
  (rawInsert_reference_natural r l k b L hlow hup side π P).trans
    (congrArg (rawInsert r k b L side π) hr)

omit [Fintype I] in
/-- The actual retained clean-cell carrier commutes with reference
transport. This is the literal quotient/ALL-label naturality square. -/
theorem cleanEdgeCarrier_reference_old (r : F→ℕ) (l k : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n)
    (hlow : setLength l b n=setLength k b n)
    (hup : setLength l b (n+2)=setLength k b (n+2))
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing r (setLength l b n)) (Q : RawPairing r (setLength k b n))
    (hr : rawLengthCast r hlow P=Q) (a : CleanEdge r (setLength l b n) P) :
    referenceCleanEquiv r hup (rawInsert_reference_normalized r l k b L hlow hup side π P Q hr)
      (cleanEdgeCarrierEquiv r l b L side π P (.inl a))=
        cleanEdgeCarrierEquiv r k b L side π Q (.inl (referenceCleanEquiv r hlow hr a)):=by
  apply Subtype.ext
  have hu:=referenceCleanEquiv_val r hup
    (rawInsert_reference_normalized r l k b L hlow hup side π P Q hr)
      (cleanEdgeCarrierEquiv r l b L side π P (.inl a))
  have hl:=referenceCleanEquiv_val r hlow hr a
  exact hu.trans ((oldEdge_reference_cast l k b L hlow hup a.val).trans
    (congrArg (openCleanOldEdge k b L) hl.symm))
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `reference_labels` -/

section

/-! The complete pendant ALL-label map is natural under genuine OPEN
reference change and lower raw normalization. Every upper class has a
retained representative; no fresh-class label choices are added. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I] {n : ℕ}
/-- The existing actual OPEN primitive packaged as the complete original
raw/ALL-label state. All fields are the checked primitive constructions. -/
noncomputable def pendantState (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (b : I) (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
    (S : StationaryGramSource.RawPairing (retainedDegree r l b) n)
    (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B S)
    (anchor : Fin 2→ CleanEdge r (setLength l b n) (rawPairingEquiv r l b n S))
    (ha : ∀j,(anchor j).val=openCleanSelectedOriginalEdge l b B j)
    (hs : ∀j (d : CleanEdge r (setLength l b n) (rawPairingEquiv r l b n S)),
      ¬(CleanGoodEnd r α (setLength l b n) (rawPairingEquiv r l b n S) (anchor j,B.side j) ∧
        gramChronologicalNeighbor (setLength l b n) (anchor j).val (B.side j)=some d.val))
    (hrows : NoSingletonRows r α (setLength l b n) (rawPairingEquiv r l b n S))
    {N : ℕ} (A : CleanRunLabels r α (setLength l b n) (rawPairingEquiv r l b n S) N) :
    RawCleanUnitState r α N where
  length:=setLength l b (n+2)
  raw:=rawInsert r l b B.layout B.side π (rawPairingEquiv r l b n S)
  labels:=cleanPendantRunLabelsEquiv r α l b B π S hP anchor ha hs hrows N A
  rows:=(clean_noSingletonRows_iff r α l b B π S hP).mpr hrows

section Reference
variable (r : F→ℕ) (α : F→ Attachment R I) (l k : I→ℕ) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (S₁ : StationaryGramSource.RawPairing (retainedDegree r l b) n)
  (S₂ : StationaryGramSource.RawPairing (retainedDegree r k b) n)
  (hlow : setLength l b n=setLength k b n)
  (hup : setLength l b (n+2)=setLength k b (n+2))
  (hr : rawLengthCast r hlow (rawPairingEquiv r l b n S₁)=rawPairingEquiv r k b n S₂)
  (hP₁ : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B S₁)
  (hP₂ : StationaryGramSource.OpenClean.CrossMates (retainedDegree r k b) B S₂)
  (anchor₁ : Fin 2→ CleanEdge r (setLength l b n) (rawPairingEquiv r l b n S₁))
  (anchor₂ : Fin 2→ CleanEdge r (setLength k b n) (rawPairingEquiv r k b n S₂))
  (ha₁ : ∀j,(anchor₁ j).val=openCleanSelectedOriginalEdge l b B j)
  (ha₂ : ∀j,(anchor₂ j).val=openCleanSelectedOriginalEdge k b B j)
  (hs₁ : ∀j (d : CleanEdge r (setLength l b n) (rawPairingEquiv r l b n S₁)),
    ¬(CleanGoodEnd r α (setLength l b n) (rawPairingEquiv r l b n S₁) (anchor₁ j,B.side j) ∧
      gramChronologicalNeighbor (setLength l b n) (anchor₁ j).val (B.side j)=some d.val))
  (hs₂ : ∀j (d : CleanEdge r (setLength k b n) (rawPairingEquiv r k b n S₂)),
    ¬(CleanGoodEnd r α (setLength k b n) (rawPairingEquiv r k b n S₂) (anchor₂ j,B.side j) ∧
      gramChronologicalNeighbor (setLength k b n) (anchor₂ j).val (B.side j)=some d.val))
  (hrows₁ : NoSingletonRows r α (setLength l b n) (rawPairingEquiv r l b n S₁))
  (hrows₂ : NoSingletonRows r α (setLength k b n) (rawPairingEquiv r k b n S₂))
local notation "PL" => rawPairingEquiv r l b n S₁
local notation "PK" => rawPairingEquiv r k b n S₂
local notation "QL" => rawInsert r l b (FiniteOpenDoubleGap.Boundary.layout B) (FiniteOpenDoubleGap.Boundary.side B) π PL
local notation "QK" => rawInsert r k b (FiniteOpenDoubleGap.Boundary.layout B) (FiniteOpenDoubleGap.Boundary.side B) π PK
local notation "EL" => cleanEdgeCarrierEquiv r l b (FiniteOpenDoubleGap.Boundary.layout B) (FiniteOpenDoubleGap.Boundary.side B) π PL
local notation "EK" => cleanEdgeCarrierEquiv r k b (FiniteOpenDoubleGap.Boundary.layout B) (FiniteOpenDoubleGap.Boundary.side B) π PK
local notation "TL" => referenceCleanEquiv r hlow hr
local notation "hR" => rawInsert_reference_normalized r l k b (FiniteOpenDoubleGap.Boundary.layout B) hlow hup (FiniteOpenDoubleGap.Boundary.side B) π PL PK hr
local notation "TU" => referenceCleanEquiv r hup hR
local notation "LL" => cleanPendantRunLabelsEquiv r α l b B π S₁ hP₁ anchor₁ ha₁ hs₁ hrows₁
local notation "LK" => cleanPendantRunLabelsEquiv r α k b B π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂
local notation "CK" => cleanPendantStrandEquiv r α k b B π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂

/-- Complete oriented labels commute with reference transport and the
actual lower raw normalization, on every upper original strand. -/
theorem cleanPendantRunLabelsEquiv_reference_natural {N : ℕ}
    (A : CleanRunLabels r α (setLength l b n) (rawPairingEquiv r l b n S₁) N) :
    referenceLabelsEquiv r α hup hR N (LL N A)=
      LK N (referenceLabelsEquiv r α hlow hr N A):=by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  obtain ⟨a,haq⟩:=Quotient.exists_rep ((CK) z)
  have hz : z=Quotient.mk _ ((EK) (.inl a)):=
    (CK).injective (haq.symm.trans
      (cleanPendantStrandEquiv_old r α k b B π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂ a).symm)
  subst z
  obtain ⟨a,rfl⟩:=(TL).surjective a
  have hcell:=cleanEdgeCarrier_reference_old r l k b (B).layout hlow hup (B).side π PL PK hr a
  have hleft:=referenceLabelsEquiv_clean_apply r α hup hR (LL N A) ((EL) (.inl a))
  have hq:=congrArg (Quotient.mk (cleanStrandSetoid r α (setLength k b (n+2)) QK)) hcell
  have hval:=congrArg (referenceLabelsEquiv r α hup hR N (LL N A)).val hq
  have hL:=cleanPendantRunLabelsEquiv_apply r α l b B π S₁ hP₁ anchor₁ ha₁ hs₁ hrows₁ A
    (Quotient.mk _ ((EL) (.inl a)))
  have hLC:=congrArg A.val
    (cleanPendantStrandEquiv_old r α l b B π S₁ hP₁ anchor₁ ha₁ hs₁ hrows₁ a)
  have hK:=cleanPendantRunLabelsEquiv_apply r α k b B π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂
    (referenceLabelsEquiv r α hlow hr N A) (Quotient.mk _ ((EK) (.inl ((TL) a))))
  have hKC:=congrArg (referenceLabelsEquiv r α hlow hr N A).val
    (cleanPendantStrandEquiv_old r α k b B π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂ ((TL) a))
  exact hval.symm.trans (hleft.trans (hL.trans (hLC.trans
    ((referenceLabelsEquiv_clean_apply r α hlow hr A a).symm.trans (hKC.symm.trans hK.symm)))))
/- Reference transport preserves the whole genuine primitive state,
including its raw pairing and every original oriented label. -/
include hup in
theorem pendantState_reference_natural {N : ℕ}
    (A : CleanRunLabels r α (setLength l b n) (rawPairingEquiv r l b n S₁) N) :
    pendantState r α l b B π S₁ hP₁ anchor₁ ha₁ hs₁ hrows₁ A=
      pendantState r α k b B π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂
        (referenceLabelsEquiv r α hlow hr N A):=by
  apply RawCleanUnitState.eq_of_length_raw_labels
    (pendantState r α l b B π S₁ hP₁ anchor₁ ha₁ hs₁ hrows₁ A)
    (pendantState r α k b B π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂
      (referenceLabelsEquiv r α hlow hr N A)) hup hR
  exact cleanPendantRunLabelsEquiv_reference_natural r α l k b B π S₁ S₂
    hlow hup hr hP₁ hP₂ anchor₁ anchor₂ ha₁ ha₂ hs₁ hs₂ hrows₁ hrows₂ A
end Reference
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `reference_state_transport` -/

section

/-! Literal index and normalization transport of the full OPEN primitive
state. Only actual copy/width/boundary equalities are eliminated. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I]

theorem referenceLabelsEquiv_inverse (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (hl : l=k) {P : RawPairing r l} {Q : RawPairing r k}
    (hr : rawLengthCast r hl P=Q) {N : ℕ} (A : CleanRunLabels r α l P N) :
    referenceLabelsEquiv r α hl.symm
      ((congrArg (rawLengthCast r hl.symm) hr.symm).trans (rawLengthCast_inverse r hl.symm P)) N
        (referenceLabelsEquiv r α hl hr N A)=A:=by
  cases hl
  cases hr
  rfl

/-- The complete actual primitive is independent of proved reference,
copy and width equalities, retaining every raw mate and oriented label. -/
theorem pendantState_index_natural {n m : ℕ}
    (r : F→ℕ) (α : F→ Attachment R I) (l k : I→ℕ) (b c : I)
    (hc : b=c) (hn : n=m) (B : FiniteOpenDoubleGap.Boundary n) (D : FiniteOpenDoubleGap.Boundary m)
    (hB : FiniteOpenDoubleGap.boundaryLengthCast hn B=D) (π : Equiv.Perm (Fin 2))
    (S₁ : StationaryGramSource.RawPairing (retainedDegree r l b) n)
    (S₂ : StationaryGramSource.RawPairing (retainedDegree r k c) m)
    (hlow : setLength l b n=setLength k c m)
    (hup : setLength l b (n+2)=setLength k c (m+2))
    (hr : rawLengthCast r hlow (rawPairingEquiv r l b n S₁)=rawPairingEquiv r k c m S₂)
    (hP₁ : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B S₁)
    (hP₂ : StationaryGramSource.OpenClean.CrossMates (retainedDegree r k c) D S₂)
    (anchor₁ : Fin 2→ CleanEdge r (setLength l b n) (rawPairingEquiv r l b n S₁))
    (anchor₂ : Fin 2→ CleanEdge r (setLength k c m) (rawPairingEquiv r k c m S₂))
    (ha₁ : ∀j,(anchor₁ j).val=openCleanSelectedOriginalEdge l b B j)
    (ha₂ : ∀j,(anchor₂ j).val=openCleanSelectedOriginalEdge k c D j)
    (hs₁ : ∀j (d : CleanEdge r (setLength l b n) (rawPairingEquiv r l b n S₁)),
      ¬(CleanGoodEnd r α (setLength l b n) (rawPairingEquiv r l b n S₁) (anchor₁ j,B.side j) ∧
        gramChronologicalNeighbor (setLength l b n) (anchor₁ j).val (B.side j)=some d.val))
    (hs₂ : ∀j (d : CleanEdge r (setLength k c m) (rawPairingEquiv r k c m S₂)),
      ¬(CleanGoodEnd r α (setLength k c m) (rawPairingEquiv r k c m S₂) (anchor₂ j,D.side j) ∧
        gramChronologicalNeighbor (setLength k c m) (anchor₂ j).val (D.side j)=some d.val))
    (hrows₁ : NoSingletonRows r α (setLength l b n) (rawPairingEquiv r l b n S₁))
    (hrows₂ : NoSingletonRows r α (setLength k c m) (rawPairingEquiv r k c m S₂))
    {N : ℕ} (A : CleanRunLabels r α (setLength l b n) (rawPairingEquiv r l b n S₁) N) :
    pendantState r α l b B π S₁ hP₁ anchor₁ ha₁ hs₁ hrows₁ A=
      pendantState r α k c D π S₂ hP₂ anchor₂ ha₂ hs₂ hrows₂
        (referenceLabelsEquiv r α hlow hr N A):=by
  cases hc
  cases hn
  change B=D at hB
  subst D
  exact pendantState_reference_natural r α l k b B π S₁ S₂ hlow hup hr
    hP₁ hP₂ anchor₁ anchor₂ ha₁ ha₂ hs₁ hs₂ hrows₁ hrows₂ A
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `old_edge_index_naturality` -/

section

/-! Original retained edges commute with proved copy, width and reference
casts. The insertion layout is always the actual computed layout. -/
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanOldEdge)
variable {I : Type} [Fintype I] {n m : ℕ}

omit [Fintype I] in
theorem oldEdge_index_cast (l k : I→ℕ) (b c : I) (hc : b=c) (hn : n=m)
    (L : FiniteOpenDoubleGap.Layout n)
    (hlow : setLength l b n=setLength k c m)
    (hup : setLength l b (n+2)=setLength k c (m+2))
    (a : Edge (setLength l b n)) :
    edgeLengthCast hup (openCleanOldEdge l b L a)=
      openCleanOldEdge k c (FiniteOpenDoubleGap.layoutLengthCast hn L) (edgeLengthCast hlow a):=by
  cases hc
  cases hn
  exact oldEdge_reference_cast l k b L hlow hup a

end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `raw_index_naturality` -/

section

/-! Literal OPEN naturality also transports proved copy and width equalities. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {F I : Type} [Fintype I] {n m : ℕ}

omit [Fintype I] in
theorem rawInsert_index_natural (r : F→ℕ) (l k : I→ℕ) (b c : I)
    (hc : b=c) (hn : n=m) (L : FiniteOpenDoubleGap.Layout n)
    (hlow : setLength l b n=setLength k c m)
    (hup : setLength l b (n+2)=setLength k c (m+2))
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing r (setLength l b n)) :
    rawLengthCast r hup (rawInsert r l b L side π P)=
      rawInsert r k c (FiniteOpenDoubleGap.layoutLengthCast hn L) side π
        (rawLengthCast r hlow P):=by
  cases hc
  cases hn
  exact rawInsert_reference_natural r l k b L hlow hup side π P

end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end
