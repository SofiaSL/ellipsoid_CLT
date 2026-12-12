import graph.offdiag.schur.gram.chronological_exit
import graph.multi.walk.selected.one_walk
import graph.finite.open.adjacent_boundary
import graph.offdiag.schur.open.clean_row_fibers
import graph.multi.walk.open.clean
import graph.offdiag.schur.clean.partner_transport
import graph.multi.walk.clean.ends
import graph.offdiag.schur.two.walk
import graph.stationary.open_clean_row_fibers

/-!
# Clean slot rows

This module collects the following parts, each in its own section:

- `clean_endpoints`: Both actual retained neighbors recover the sorted OPEN boundary. The insertion layout, endpoint order and endpoint sides are consequences of literal original-edge adjacency, rather than extra reader d
- `clean_retained`: Literal retained original mates in the generic same-copy OPEN chart. This gives genuine lower clean cells when the canonical reader retains the penultimate cell and its actual partner. No row kernel i
- `clean_carrier`: Exact clean-edge carrier of the genuine same-copy OPEN insertion. Every old clean cell survives, both fresh edges form their actual cell, and a retained edge cannot acquire a fresh partner.
- `clean_cell_data`: The actual cell involution and its two original permutations commute with the full old/fresh carrier. No generated-support premise is used.
- `clean_raw_injective`: The retained original word is uniquely determined by the full upper raw matching, independently of the two new endpoint/port orientations.
- `clean_row_guards`: The complete actual physical-row supports and no-return predicates through the same-copy OPEN raw unit. All retained source slots are included in the chart; numerical coincidence is unrelated to these
- `clean_slot_rows`: Literal selected and retained physical-row charts for the actual same-copy OPEN unit, retaining every source slot and both terminal gaps.
-/

/-! ## `clean_endpoints` -/

section

/-! Both actual retained neighbors recover the sorted OPEN boundary.
The insertion layout, endpoint order and endpoint sides are consequences
of literal original-edge adjacency, rather than extra reader data. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor gramChronologicalNeighbor_spec)
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same
  openCleanOldEdge openCleanOldEdge_selected openCleanFreshEdge)
variable {I : Type} [Fintype I] {n : ℕ}
section Endpoints
variable (l : I→ℕ) (b : I) (L : FiniteOpenDoubleGap.Layout n)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)

omit [Fintype I] in
theorem retained_neighbor_fresh_endpoint (a : MultiWalkSource.Edge low) (t j : Fin 2)
    (hn : gramChronologicalNeighbor up (openCleanOldEdge l b L a) t=
      some (openCleanFreshEdge l b L j)) :
    ∃e : Fin n,a=(Sigma.mk b (Fin.cast (setLength_same l b n).symm e)) ∧
      (if t=0 then (FiniteOpenDoubleGap.edgeEquiv L (.inr j)).val+1=(FiniteOpenDoubleGap.old L e).val
        else (FiniteOpenDoubleGap.edgeEquiv L (.inr j)).val=(FiniteOpenDoubleGap.old L e).val+1):=by
  have hs:=gramChronologicalNeighbor_spec up (openCleanOldEdge l b L a)
    (openCleanFreshEdge l b L j) t hn
  have hc : b=a.1:=hs.1
  rcases a with ⟨i,a⟩
  change b=i at hc
  subst i
  let e : Fin n:=⟨a.val,by simpa only [setLength_same] using a.isLt⟩
  have ha : (Sigma.mk b a : MultiWalkSource.Edge low)=
      Sigma.mk b (Fin.cast (setLength_same l b n).symm e):=rfl
  have ho : (openCleanOldEdge l b L (Sigma.mk b a)).2.val=(FiniteOpenDoubleGap.old L e).val:=
    congrArg (fun x : MultiWalkSource.Edge (setLength l b (n+2))=>x.2.val)
      (openCleanOldEdge_selected l b L e)
  have hf : (openCleanFreshEdge l b L j).2.val=(FiniteOpenDoubleGap.edgeEquiv L (.inr j)).val:=rfl
  have hi:=hs.2
  rw [ho,hf] at hi
  exact ⟨e,ha,hi⟩

variable (a : Fin 2→ MultiWalkSource.Edge (setLength l b n)) (side : Fin 2→ Fin 2)
  (hn : ∀j : Fin 2,gramChronologicalNeighbor (setLength l b (n+2)) (openCleanOldEdge l b L (a j)) (side j)=
    some (openCleanFreshEdge l b L j))

noncomputable def retainedNeighborEndpoint (j : Fin 2) : Fin n×Fin 2:=
  (Classical.choose (retained_neighbor_fresh_endpoint l b L (a j) (side j) j (hn j)),side j)

omit [Fintype I] in
theorem retainedNeighborEndpoint_edge (j : Fin 2) :
    a j=(Sigma.mk b (Fin.cast (setLength_same l b n).symm
      (retainedNeighborEndpoint l b L a side hn j).1)):=
  (Classical.choose_spec (retained_neighbor_fresh_endpoint l b L (a j) (side j) j (hn j))).1

omit [Fintype I] in
theorem retainedNeighborEndpoint_adjacent (j : Fin 2) :
    if (retainedNeighborEndpoint l b L a side hn j).2=0
      then (FiniteOpenDoubleGap.edgeEquiv L (.inr j)).val+1=
        (FiniteOpenDoubleGap.old L (retainedNeighborEndpoint l b L a side hn j).1).val
      else (FiniteOpenDoubleGap.edgeEquiv L (.inr j)).val=
        (FiniteOpenDoubleGap.old L (retainedNeighborEndpoint l b L a side hn j).1).val+1:=
  (Classical.choose_spec (retained_neighbor_fresh_endpoint l b L (a j) (side j) j (hn j))).2

noncomputable def retainedNeighborEndpointEmbedding (ha : Function.Injective a) :
    Fin 2↪(Fin n×Fin 2) where
  toFun:=retainedNeighborEndpoint l b L a side hn
  inj':=by
    intro i j h
    apply ha
    rw [retainedNeighborEndpoint_edge l b L a side hn i,
      retainedNeighborEndpoint_edge l b L a side hn j]
    exact congrArg (fun e : Fin n×Fin 2=>
      (Sigma.mk b (Fin.cast (setLength_same l b n).symm e.1) : MultiWalkSource.Edge low)) h

noncomputable def retainedNeighborBoundary (ha : Function.Injective a) : FiniteOpenDoubleGap.Boundary n:=
  FiniteOpenDoubleGap.Boundary.ofAdjacent L
    (retainedNeighborEndpointEmbedding l b L a side hn ha)
    (retainedNeighborEndpoint_adjacent l b L a side hn)

omit [Fintype I] in
theorem retainedNeighborBoundary_layout (ha : Function.Injective a) :
    (retainedNeighborBoundary l b L a side hn ha).layout=L:=
  FiniteOpenDoubleGap.Boundary.ofAdjacent_layout L
    (retainedNeighborEndpointEmbedding l b L a side hn ha)
    (retainedNeighborEndpoint_adjacent l b L a side hn)

omit [Fintype I] in
@[simp] theorem retainedNeighborBoundary_side (ha : Function.Injective a) (j : Fin 2) :
    (retainedNeighborBoundary l b L a side hn ha).side j=side j:=rfl

omit [Fintype I] in
theorem retainedNeighborBoundary_edge (ha : Function.Injective a) (j : Fin 2) :
    a j=(Sigma.mk b (Fin.cast (setLength_same l b n).symm
      ((retainedNeighborBoundary l b L a side hn ha).endpoint j).1)):=
  retainedNeighborEndpoint_edge l b L a side hn j
end Endpoints
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `clean_retained` -/

section

/-! Literal retained original mates in the generic same-copy OPEN chart.
This gives genuine lower clean cells when the canonical reader retains
the penultimate cell and its actual partner. No row kernel is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same setLength_other openCleanOldEdge openCleanOldEdge_selected openCleanOldEdge_other)
variable {F I : Type} [Fintype I] {n : ℕ}

noncomputable def oldSlots (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) :
    GlobalSlots (MultiWalkSource.degree r (setLength l b n))↪
      GlobalSlots (MultiWalkSource.degree r (setLength l b (n+2))):=
  (slotEquiv r l b n).symm.toEmbedding.trans
    ((Function.Embedding.inl.trans (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree r l b) L).toEmbedding).trans
      (slotEquiv r l b (n+2)).toEmbedding)

omit [Fintype I] in
theorem oldSlots_chart (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n)
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) n)) :
    oldSlots r l b L (slotEquiv r l b n z)=
      slotEquiv r l b (n+2)
        (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree r l b) L (.inl z)):=by
  simp only [oldSlots,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply,
    Function.Embedding.inl_apply]

omit [Fintype I] in
theorem oldSlots_mate (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : MultiWalkSource.RawPairing r (setLength l b n))
    (z : GlobalSlots (MultiWalkSource.degree r (setLength l b n))) :
    (rawInsert r l b L side π P).val (oldSlots r l b L z)=
      oldSlots r l b L (P.val z):=by
  obtain ⟨Q,rfl⟩:=(rawPairingEquiv r l b n).surjective P
  obtain ⟨w,rfl⟩:=(slotEquiv r l b n).surjective z
  simp only [rawInsert,Equiv.symm_apply_apply]
  rw [oldSlots_chart,rawPairingEquiv_mate,StationaryGramSource.OpenClean.cleanRawInsert_old,
    rawPairingEquiv_mate,oldSlots_chart]

private def portSlot (r : F→ℕ) (l : I→ℕ) (a : Edge l) (w : Fin 4) :
    GlobalSlots (MultiWalkSource.degree r l):=
  ⟨.inr ⟨a.1,(a.2,w)⟩,⟨0,by change 0<1;omega⟩⟩

omit [Fintype I] in
private theorem retainedSlot_ext {r : F→ℕ} {l : I→ℕ}
    (z w : GlobalSlots (MultiWalkSource.degree r l)) (hf : z.1=w.1) (hv : z.2.val=w.2.val) : z=w:=by
  rcases z with ⟨z,a⟩
  rcases w with ⟨w,b⟩
  change z=w at hf
  subst w
  have he : a=b:=Fin.ext hv
  subst b
  rfl

omit [Fintype I] in
private theorem slotEquiv_other_port (r : F→ℕ) (l : I→ℕ) (b : I)
    (n : ℕ) (j : I) (hj : j≠b) (e : Fin (l j)) (w : Fin 4) :
    slotEquiv r l b n
      ⟨.inl (.inr ⟨j,(⟨e.val,by simpa only [setLength_other l b j 0 hj] using e.isLt⟩,w)⟩),
        ⟨0,by change 0<1;omega⟩⟩=
      portSlot r (setLength l b n)
        ⟨j,⟨e.val,by simpa only [setLength_other l b j n hj] using e.isLt⟩⟩ w:=by
  apply retainedSlot_ext
  · rw [slotEquiv_factor]
    dsimp only [factorEquiv]
    simp only [Equiv.coe_fn_mk,factorForward,dite_eq_right hj]
    rfl
  · rfl

omit [Fintype I] in
private theorem oldSlots_selected_port (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (e : Fin n) (w : Fin 4) :
    oldSlots r l b L (portSlot r (setLength l b n)
      ⟨b,⟨e.val,by simpa only [setLength_same l b n] using e.isLt⟩⟩ w)=
      portSlot r (setLength l b (n+2))
      ⟨b,⟨(FiniteOpenDoubleGap.edgeEquiv L (.inl e)).val,by simpa only [setLength_same l b (n+2)] using (FiniteOpenDoubleGap.edgeEquiv L (.inl e)).isLt⟩⟩ w:=by
  let z : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) n):=
    ⟨.inr (e,w),⟨0,by change 0<1;omega⟩⟩
  have hz : slotEquiv r l b n z=portSlot r (setLength l b n)
      ⟨b,⟨e.val,by simpa only [setLength_same l b n] using e.isLt⟩⟩ w:=rfl
  rw [←hz,oldSlots_chart]
  rfl

omit [Fintype I] in
private theorem oldSlots_other_port (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (j : I) (hj : j≠b) (e : Fin (l j)) (w : Fin 4) :
    oldSlots r l b L (portSlot r (setLength l b n)
      ⟨j,⟨e.val,by simpa only [setLength_other l b j n hj] using e.isLt⟩⟩ w)=
      portSlot r (setLength l b (n+2))
      ⟨j,⟨e.val,by simpa only [setLength_other l b j (n+2) hj] using e.isLt⟩⟩ w:=by
  rw [←slotEquiv_other_port r l b n j hj e w,oldSlots_chart]
  let f : RetainedFactor (F:=F) l b:=.inr ⟨j,
    (⟨e.val,by simpa only [setLength_other l b j 0 hj] using e.isLt⟩,w)⟩
  let a : Fin (retainedDegree r l b f):=⟨0,by change 0<1;omega⟩
  change slotEquiv r l b (n+2)
    (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree r l b) L (.inl ⟨.inl f,a⟩))=_
  exact (congrArg (slotEquiv r l b (n+2))
    (StationaryGramSource.OpenClean.cleanSlotEquiv_source (retainedDegree r l b) L f a)).trans
      (slotEquiv_other_port r l b (n+2) j hj e w)

omit [Fintype I] in
theorem oldSlots_gramSlot (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (a : Edge (setLength l b n)) (u t : Fin 2) :
    oldSlots r l b L (gramSlot r (setLength l b n) a u t)=
      gramSlot r (setLength l b (n+2)) (openCleanOldEdge l b L a) u t:=by
  rcases a with ⟨j,e⟩
  let w : Fin 4:=⟨u.val+2*t.val,by have hu:=u.isLt;have ht:=t.isLt;omega⟩
  by_cases hj : j=b
  · subst j
    let e0 : Fin n:=⟨e.val,by simpa only [setLength_same] using e.isLt⟩
    have he : (⟨b,e⟩ : Edge (setLength l b n))=
      ⟨b,⟨e0.val,by simpa only [setLength_same] using e0.isLt⟩⟩:=rfl
    rw [he,openCleanOldEdge_selected]
    exact oldSlots_selected_port r l b L e0 w
  · let e0 : Fin (l j):=⟨e.val,by simpa only [setLength_other l b j n hj] using e.isLt⟩
    have he : (⟨j,e⟩ : Edge (setLength l b n))=
      ⟨j,⟨e0.val,by simpa only [setLength_other l b j n hj] using e0.isLt⟩⟩:=rfl
    rw [he,openCleanOldEdge_other l b L j hj]
    exact oldSlots_other_port r l b L j hj e0 w

omit [Fintype I] in
theorem cleanPartner_old_iff (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : MultiWalkSource.RawPairing r (setLength l b n))
    (a d : Edge (setLength l b n)) :
    CleanPartner r (setLength l b (n+2)) (rawInsert r l b L side π P)
      (openCleanOldEdge l b L a) (openCleanOldEdge l b L d)↔
      CleanPartner r (setLength l b n) P a d:=by
  constructor
  · rintro ⟨hne,σ,η,h⟩
    exact ⟨fun he=>hne (congrArg (openCleanOldEdge l b L) he),σ,η,
      (eightMates_transport_iff P.val (rawInsert r l b L side π P).val
        (gramSlot r (setLength l b n)) (gramSlot r (setLength l b (n+2)))
        (oldSlots r l b L) (openCleanOldEdge l b L)
        (oldSlots_gramSlot r l b L) (oldSlots_mate r l b L side π P)
        a d σ η).mp h⟩
  · rintro ⟨hne,σ,η,h⟩
    exact ⟨fun he=>hne ((openCleanOldEdge l b L).injective he),σ,η,
      (eightMates_transport_iff P.val (rawInsert r l b L side π P).val
        (gramSlot r (setLength l b n)) (gramSlot r (setLength l b (n+2)))
        (oldSlots r l b L) (openCleanOldEdge l b L)
        (oldSlots_gramSlot r l b L) (oldSlots_mate r l b L side π P)
        a d σ η).mpr h⟩
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `clean_carrier` -/

section

/-! Exact clean-edge carrier of the genuine same-copy OPEN insertion.
Every old clean cell survives, both fresh edges form their actual cell,
and a retained edge cannot acquire a fresh partner. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanOldEdge openCleanFreshEdge openCleanFreshEdge_injective openCleanOldEdge_ne_fresh openCleanOriginalEdgeEquiv)
variable {F I : Type} [Fintype I] {n : ℕ}

noncomputable def cleanNewSlots (r : F→ℕ) (l : I→ℕ)
    (b : I) (L : FiniteOpenDoubleGap.Layout n) :
    GramWickSlot 2↪GlobalSlots (MultiWalkSource.degree r (setLength l b (n+2))) :=
  (Function.Embedding.inr.trans (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree r l b) L).toEmbedding).trans
    (slotEquiv r l b (n+2)).toEmbedding

omit [Fintype I] in
theorem oldSlots_ne_cleanNewSlots (r : F→ℕ) (l : I→ℕ)
    (b : I) (L : FiniteOpenDoubleGap.Layout n)
    (z : GlobalSlots (MultiWalkSource.degree r (setLength l b n))) (w : GramWickSlot 2) :
    oldSlots r l b L z≠cleanNewSlots r l b L w := by
  intro he
  change slotEquiv r l b (n+2)
    (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree r l b) L
      (.inl ((slotEquiv r l b n).symm z)))=
    slotEquiv r l b (n+2)
      (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree r l b) L (.inr w)) at he
  have hh:=(StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree r l b) L).injective
    ((slotEquiv r l b (n+2)).injective he)
  cases hh

omit [Fintype I] in
theorem cleanNewSlots_state (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (j t u : Fin 2) :
    cleanNewSlots r l b L (gramCorePathNewSlotEquiv side ((j,t),u))=
      gramSlot r (setLength l b (n+2)) (openCleanFreshEdge l b L j)
        u (gramCorePathSidePerm (side j) t):=
  freshSlot r l b L side j t u

section Carrier
variable (r : F→ℕ) (l : I→ℕ) (b : I)
  (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : MultiWalkSource.RawPairing r (setLength l b n))
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => P
local notation "Q" => rawInsert r l b L side π P

omit [Fintype I] in
theorem clean_old_fresh_partner_false (a : Edge low) (j : Fin 2) :
    ¬CleanPartner r up Q (openCleanOldEdge l b L a) (openCleanFreshEdge l b L j) := by
  rintro ⟨hne,σ,η,h⟩
  let t:=(gramCorePathSidePerm (side j)).symm (η 0)
  have hf:=cleanNewSlots_state r l b L side j t (σ 0)
  dsimp only [t] at hf
  rw [Equiv.apply_symm_apply] at hf
  have hm : oldSlots r l b L ((P₀).val (gramSlot r low a 0 0))=
      gramSlot r up (openCleanFreshEdge l b L j) (σ 0) (η 0) := by
    calc
      oldSlots r l b L ((P₀).val (gramSlot r low a 0 0))=
          (Q).val (oldSlots r l b L (gramSlot r low a 0 0)):=
        (oldSlots_mate r l b L side π P _).symm
      _=gramSlot r up (openCleanFreshEdge l b L j) (σ 0) (η 0):=by
        rw [oldSlots_gramSlot]
        exact h 0 0
  exact oldSlots_ne_cleanNewSlots r l b L _ _ (hm.trans hf.symm)

omit [Fintype I] in
theorem clean_old_clean_iff (a : Edge low) :
    (∃d,CleanPartner r up Q (openCleanOldEdge l b L a) d)↔
      ∃d,CleanPartner r low P₀ a d := by
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨x,rfl⟩:=(openCleanOriginalEdgeEquiv l b L).surjective d
    cases x with
    | inl e=>
      change CleanPartner r up Q (openCleanOldEdge l b L a)
        (openCleanOldEdge l b L e) at hd
      exact ⟨e,(cleanPartner_old_iff r l b L side π P a e).mp hd⟩
    | inr j=>
      change CleanPartner r up Q (openCleanOldEdge l b L a)
        (openCleanFreshEdge l b L j) at hd
      exact (clean_old_fresh_partner_false r l b L side π P a j hd).elim
  · rintro ⟨d,hd⟩
    exact ⟨openCleanOldEdge l b L d,
      (cleanPartner_old_iff r l b L side π P a d).mpr hd⟩

omit [Fintype I] in
theorem clean_fresh_partner :
    CleanPartner r up Q (openCleanFreshEdge l b L 0) (openCleanFreshEdge l b L 1) := by
  refine ⟨fun he=>(show (0 : Fin 2)≠1 by decide) (openCleanFreshEdge_injective l b L he),
    π,(gramCorePathSidePerm (side 0)).symm.trans (gramCorePathSidePerm (side 1)),?_⟩
  intro u t
  let t₀:=(gramCorePathSidePerm (side 0)).symm t
  have hm : (Q).val (cleanNewSlots r l b L (gramCorePathNewSlotEquiv side ((0,t₀),u)))=
      cleanNewSlots r l b L (gramCorePathNewSlotEquiv side ((1,t₀),π u)) := by
    change (Q).val (slotEquiv r l b (n+2)
      (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree r l b) L
        (.inr (gramCorePathNewSlotEquiv side ((0,t₀),u)))))=_
    change (rawPairingEquiv r l b (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree r l b) L side π
        ((rawPairingEquiv r l b n).symm P))).val _=_
    rw [rawPairingEquiv_mate,StationaryGramSource.OpenClean.cleanRawInsert_new,gramCorePathNewRawPairing_apply]
    simp only [gramCorePathNewMate,ite_true]
    rfl
  rw [cleanNewSlots_state,cleanNewSlots_state] at hm
  dsimp only [t₀] at hm
  rw [Equiv.apply_symm_apply] at hm
  exact hm

noncomputable def cleanEdgeCarrierForward : CleanEdge r low P₀⊕Fin 2→ CleanEdge r up Q
  | .inl a=>⟨openCleanOldEdge l b L a.val,(clean_old_clean_iff r l b L side π P a.val).mpr a.property⟩
  | .inr j=>⟨openCleanFreshEdge l b L j,by
      fin_cases j
      · change ∃d,CleanPartner r up Q (openCleanFreshEdge l b L 0) d
        exact ⟨_,clean_fresh_partner r l b L side π P⟩
      · change ∃d,CleanPartner r up Q (openCleanFreshEdge l b L 1) d
        exact ⟨_,CleanPartner.symm r up Q (clean_fresh_partner r l b L side π P)⟩⟩

omit [Fintype I] in
theorem cleanEdgeCarrierForward_injective : Function.Injective (cleanEdgeCarrierForward r l b L side π P) := by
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
theorem cleanEdgeCarrierForward_surjective : Function.Surjective (cleanEdgeCarrierForward r l b L side π P) := by
  intro a
  obtain ⟨x,hx⟩:=(openCleanOriginalEdgeEquiv l b L).surjective a.val
  cases x with
  | inl e=>
    have he : openCleanOldEdge l b L e=a.val:=hx
    have hc : ∃d,CleanPartner r up Q (openCleanOldEdge l b L e) d:=by rw [he];exact a.property
    refine ⟨.inl ⟨e,(clean_old_clean_iff r l b L side π P e).mp hc⟩,Subtype.ext he⟩
  | inr j=>exact ⟨.inr j,Subtype.ext hx⟩

noncomputable def cleanEdgeCarrierEquiv : CleanEdge r low P₀⊕Fin 2≃CleanEdge r up Q:=
  Equiv.ofBijective (cleanEdgeCarrierForward r l b L side π P)
    ⟨cleanEdgeCarrierForward_injective r l b L side π P,
      cleanEdgeCarrierForward_surjective r l b L side π P⟩
end Carrier
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `clean_cell_data` -/

section

/-! The actual cell involution and its two original permutations commute
with the full old/fresh carrier. No generated-support premise is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength openCleanOldEdge openCleanFreshEdge)
variable {F I : Type} [Fintype I] {n : ℕ}
section Data
variable (r : F→ℕ) (l : I→ℕ) (b : I)
  (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : MultiWalkSource.RawPairing r (setLength l b n))
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => P
local notation "Q" => rawInsert r l b L side π P
local notation "E" => cleanEdgeCarrierEquiv r l b L side π P

omit [Fintype I] in
@[simp] theorem cleanEdgeCarrier_mate_old (a : CleanEdge r low P₀) :
    cleanMate r up Q (E (.inl a))=E (.inl (cleanMate r low P₀ a)) := by
  apply Subtype.ext
  exact CleanPartner.unique r up Q
    (cleanMate_relation r up Q (E (.inl a)))
    ((cleanPartner_old_iff r l b L side π P a.val
      (cleanMate r low P₀ a).val).mpr (cleanMate_relation r low P₀ a))

omit [Fintype I] in
@[simp] theorem cleanEdgeCarrier_mate_fresh (j : Fin 2) :
    cleanMate r up Q (E (.inr j))=E (.inr j.rev) := by
  apply Subtype.ext
  fin_cases j
  · change (cleanMate r up Q (E (.inr 0))).val=openCleanFreshEdge l b L 1
    exact CleanPartner.unique r up Q
      (cleanMate_relation r up Q (E (.inr 0)))
      (clean_fresh_partner r l b L side π P)
  · change (cleanMate r up Q (E (.inr 1))).val=openCleanFreshEdge l b L 0
    exact CleanPartner.unique r up Q
      (cleanMate_relation r up Q (E (.inr 1)))
      (CleanPartner.symm r up Q (clean_fresh_partner r l b L side π P))

omit [Fintype I] in
theorem cleanEdgeCarrier_data_old (a : CleanEdge r low P₀) :
    cleanCellData r up Q (E (.inl a))=cleanCellData r low P₀ a := by
  have hm (u t : Fin 2) : (Q).val (gramSlot r up (E (.inl a)).val u t)=
      gramSlot r up (E (.inl (cleanMate r low P₀ a))).val
        ((cleanCellData r low P₀ a).1 u) ((cleanCellData r low P₀ a).2 t) := by
    change (Q).val (gramSlot r up (openCleanOldEdge l b L a.val) u t)=_
    rw [←oldSlots_gramSlot,oldSlots_mate,cleanCellData_mates,oldSlots_gramSlot]
    rfl
  have hdata:=cleanPartner_data_unique r up Q (E (.inl a)).val
    (cleanMate r up Q (E (.inl a))).val
    (E (.inl (cleanMate r low P₀ a))).val
    (cleanCellData r up Q (E (.inl a))).1 (cleanCellData r up Q (E (.inl a))).2
    (cleanCellData r low P₀ a).1 (cleanCellData r low P₀ a).2
    (cleanCellData_mates r up Q (E (.inl a))) hm
  exact Prod.ext hdata.2.1 hdata.2.2

omit [Fintype I] in
theorem cleanEdgeCarrier_fresh_mates (u t : Fin 2) :
    (Q).val (gramSlot r up (openCleanFreshEdge l b L 0) u t)=
      gramSlot r up (openCleanFreshEdge l b L 1) (π u)
        (((gramCorePathSidePerm (side 0)).symm.trans (gramCorePathSidePerm (side 1))) t) := by
  let t₀:=(gramCorePathSidePerm (side 0)).symm t
  have hm : (Q).val (cleanNewSlots r l b L (gramCorePathNewSlotEquiv side ((0,t₀),u)))=
      cleanNewSlots r l b L (gramCorePathNewSlotEquiv side ((1,t₀),π u)) := by
    change (Q).val (slotEquiv r l b (n+2)
      (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree r l b) L
        (.inr (gramCorePathNewSlotEquiv side ((0,t₀),u)))))=_
    change (rawPairingEquiv r l b (n+2)
      (StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree r l b) L side π
        ((rawPairingEquiv r l b n).symm P))).val _=_
    rw [rawPairingEquiv_mate,StationaryGramSource.OpenClean.cleanRawInsert_new,gramCorePathNewRawPairing_apply]
    simp only [gramCorePathNewMate,ite_true]
    rfl
  rw [cleanNewSlots_state,cleanNewSlots_state] at hm
  dsimp only [t₀] at hm
  rw [Equiv.apply_symm_apply] at hm
  exact hm

omit [Fintype I] in
theorem cleanEdgeCarrier_data_fresh_zero :
    cleanCellData r up Q (E (.inr 0))=
      (π,(gramCorePathSidePerm (side 0)).symm.trans (gramCorePathSidePerm (side 1))) := by
  have hd:=cleanPartner_data_unique r up Q (E (.inr 0)).val
    (cleanMate r up Q (E (.inr 0))).val (openCleanFreshEdge l b L 1)
    (cleanCellData r up Q (E (.inr 0))).1 (cleanCellData r up Q (E (.inr 0))).2
    π ((gramCorePathSidePerm (side 0)).symm.trans (gramCorePathSidePerm (side 1)))
    (cleanCellData_mates r up Q (E (.inr 0)))
    (cleanEdgeCarrier_fresh_mates r l b L side π P)
  exact Prod.ext hd.2.1 hd.2.2
end Data
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `clean_raw_injective` -/

section

/-! The retained original word is uniquely determined by the full upper
raw matching, independently of the two new endpoint/port orientations. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {F I : Type} [Fintype I] {n : ℕ}

omit [Fintype I] in
theorem rawInsert_old_recover (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (s t : Fin 2→ Fin 2)
    (π σ : Equiv.Perm (Fin 2))
    (P Q : RawPairing r (setLength l b n))
    (h : rawInsert r l b L s π P=rawInsert r l b L t σ Q) : P=Q:=by
  apply Wick.Pairing.ext
  intro z
  have hz:=congrArg (fun U : RawPairing r (setLength l b (n+2))=>U.val (oldSlots r l b L z)) h
  exact (oldSlots r l b L).injective
    ((oldSlots_mate r l b L s π P z).symm.trans
      (hz.trans (oldSlots_mate r l b L t σ Q z)))

omit [Fintype I] in
theorem rawInsert_injective (r : F→ℕ) (l : I→ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) :
    Function.Injective (rawInsert r l b L s π):=fun P Q h=>
  rawInsert_old_recover r l b L s s π π P Q h

end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `clean_row_guards` -/

section

/-! The complete actual physical-row supports and no-return predicates
through the same-copy OPEN raw unit. All retained source slots are included in
the chart; numerical coincidence is unrelated to these generated fibers. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {F R I : Type} [Fintype R] [Fintype I]

noncomputable def oldRowMap (l : I→ℕ) (b : I) {n : ℕ}
    (B : FiniteOpenDoubleGap.Boundary n) :
    Row R I (setLength l b n)→ Row R I (setLength l b (n+2)):=fun v=>
  rowEquiv (R:=R) l b (n+2)
    (StationaryGramSource.OpenClean.rowEquiv B (.inl ((rowEquiv (R:=R) l b n).symm v)))

noncomputable def freshRow (l : I→ℕ) (b : I) {n : ℕ}
    (B : FiniteOpenDoubleGap.Boundary n) (j : Fin 2) : Row R I (setLength l b (n+2)):=
  rowEquiv (R:=R) l b (n+2) (StationaryGramSource.OpenClean.rowEquiv B (.inr j))

noncomputable def cleanPhysicalRowEquiv (l : I→ℕ) (b : I) {n : ℕ}
    (B : FiniteOpenDoubleGap.Boundary n) :
    Row R I (setLength l b n)⊕Fin 2≃Row R I (setLength l b (n+2)):=
  (Equiv.sumCongr (rowEquiv (R:=R) l b n).symm (Equiv.refl _)).trans
    ((StationaryGramSource.OpenClean.rowEquiv B).trans (rowEquiv (R:=R) l b (n+2)))

omit [Fintype R] [Fintype I] in
theorem oldRowMap_injective (l : I→ℕ) (b : I) {n : ℕ}
    (B : FiniteOpenDoubleGap.Boundary n) : Function.Injective (oldRowMap (R:=R) l b B):=by
  intro v w h
  exact Sum.inl.inj ((cleanPhysicalRowEquiv (R:=R) l b B).injective h)

omit [Fintype R] [Fintype I] in
theorem freshRow_injective (l : I→ℕ) (b : I) {n : ℕ}
    (B : FiniteOpenDoubleGap.Boundary n) : Function.Injective (freshRow (R:=R) l b B):=by
  intro v w h
  exact Sum.inr.inj ((cleanPhysicalRowEquiv (R:=R) l b B).injective h)

omit [Fintype R] [Fintype I] in
theorem oldRowMap_ne_fresh (l : I→ℕ) (b : I) {n : ℕ}
    (B : FiniteOpenDoubleGap.Boundary n) (v : Row R I (setLength l b n)) (j : Fin 2) :
    oldRowMap (R:=R) l b B v≠freshRow (R:=R) l b B j:=by
  intro h
  change cleanPhysicalRowEquiv (R:=R) l b B (.inl v)=
    cleanPhysicalRowEquiv (R:=R) l b B (.inr j) at h
  have he:=(cleanPhysicalRowEquiv (R:=R) l b B).injective h
  cases he

noncomputable def rowFiberChartEquiv (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (b : I) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)
    (v : StationaryGramSource.PhysicalRow (RetainedRow (R:=R) l b) n) :
    StationaryGramSource.OpenClean.RowFiber (retainedDegree r l b) (retainedAttachment α l b) P v≃
      {w : Row R I (setLength l b n) //
        (rowSetoid r α (setLength l b n) (rawPairingEquiv r l b n P)).r w
          (rowEquiv (R:=R) l b n v)}:=
  Equiv.subtypeEquiv (rowEquiv (R:=R) l b n)
    (fun w=>rowSetoid_chart_iff r α l b n P w v)

omit [Fintype R] [Fintype I] in
theorem noReturnAt_chart (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (b : I) (n : ℕ)
    (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)
    (v : StationaryGramSource.PhysicalRow (RetainedRow (R:=R) l b) n) :
    RowSlotSubstitution.NoReturnAt
      (fun z : GlobalSlots (degree r (setLength l b n))=>factorRow α (setLength l b n) z.1)
      (rawPairingEquiv r l b n P).val (rowEquiv (R:=R) l b n v)↔
      RowSlotSubstitution.NoReturnAt
        (fun z : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) n)=>
          StationaryGramSource.factorRow (retainedAttachment α l b) n z.1) P.val v:=
  RowSlotSubstitution.noReturnAt_equiv P.val (rawPairingEquiv r l b n P).val
    (slotEquiv r l b n) (rowEquiv (R:=R) l b n).toEmbedding _ _
    (rawPairingEquiv_mate r l b n P)
    (fun z=>(slotRow_chart r α l b n z).symm) v

section Inserted
variable {n : ℕ} (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n) (π : Equiv.Perm (Fin 2))
  (P : StationaryGramSource.RawPairing (retainedDegree r l b) n)
  (hP : StationaryGramSource.OpenClean.CrossMates (retainedDegree r l b) B P)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)
local notation "P₀" => rawPairingEquiv r l b n P
local notation "Q₀" => StationaryGramSource.OpenClean.cleanRawInsert (retainedDegree r l b) B.layout B.side π P
local notation "Q" => rawInsert r l b B.layout B.side π P₀
include hP

omit [Fintype R] [Fintype I] in
theorem inserted_old_rowFiber_card (v : Row R I low) :
    Nat.card {w : Row R I up // (rowSetoid r α up Q).r w (oldRowMap (R:=R) l b B v)}=
      Nat.card {w : Row R I low // (rowSetoid r α low P₀).r w v}:=by
  have hQ : Q=rawPairingEquiv r l b (n+2) Q₀:=by
    unfold rawInsert
    rw [Equiv.symm_apply_apply]
  rw [hQ]
  let z:=(rowEquiv (R:=R) l b n).symm v
  have hu:=Nat.card_congr (rowFiberChartEquiv r α l b (n+2) Q₀
    (StationaryGramSource.OpenClean.rowEquiv B (.inl z)))
  have hl:=Nat.card_congr (rowFiberChartEquiv r α l b n P z)
  have hf:=StationaryGramSource.OpenClean.oldRowFiber_card (retainedDegree r l b)
    (retainedAttachment α l b) B π P hP z
  simpa only [z,oldRowMap,rawInsert,Equiv.symm_apply_apply,Equiv.apply_symm_apply] using hu.symm.trans (hf.trans hl)

omit [Fintype R] [Fintype I] in
theorem inserted_fresh_rowFiber_card (j : Fin 2) :
    Nat.card {w : Row R I up // (rowSetoid r α up Q).r w (freshRow (R:=R) l b B j)}=2:=by
  have hQ : Q=rawPairingEquiv r l b (n+2) Q₀:=by
    unfold rawInsert
    rw [Equiv.symm_apply_apply]
  rw [hQ]
  have hu:=Nat.card_congr (rowFiberChartEquiv r α l b (n+2) Q₀
    (StationaryGramSource.OpenClean.rowEquiv B (.inr j)))
  have hf:=StationaryGramSource.OpenClean.freshRowFiber_card (retainedDegree r l b)
    (retainedAttachment α l b) B π P hP j
  simpa only [freshRow,rawInsert,Equiv.symm_apply_apply] using hu.symm.trans hf

omit [Fintype R] [Fintype I] in
theorem clean_noReturn_old_iff (v : Row R I low) :
    RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (degree r up)=>factorRow α up z.1)
      (Q).val (oldRowMap (R:=R) l b B v)↔
      RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (degree r low)=>factorRow α low z.1)
        (P₀).val v:=by
  let z:=(rowEquiv (R:=R) l b n).symm v
  have hu:=noReturnAt_chart r α l b (n+2) Q₀
    (StationaryGramSource.OpenClean.rowEquiv B (.inl z))
  have hg:=(StationaryGramSource.OpenClean.clean_noReturn_old_iff_and_fresh (retainedDegree r l b)
    (retainedAttachment α l b) B π P hP).1 z
  have hl:=noReturnAt_chart r α l b n P z
  simpa only [z,oldRowMap,rawInsert,Equiv.symm_apply_apply,Equiv.apply_symm_apply] using hu.trans (hg.trans hl.symm)

omit [Fintype R] [Fintype I] in
theorem clean_noReturn_fresh (j : Fin 2) :
    RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (degree r up)=>factorRow α up z.1)
      (Q).val (freshRow (R:=R) l b B j):=by
  have h:= (noReturnAt_chart r α l b (n+2) Q₀
    (StationaryGramSource.OpenClean.rowEquiv B (.inr j))).mpr
      ((StationaryGramSource.OpenClean.clean_noReturn_old_iff_and_fresh (retainedDegree r l b)
        (retainedAttachment α l b) B π P hP).2 j)
  simpa only [freshRow,rawInsert,Equiv.symm_apply_apply] using h
end Inserted
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end

/-! ## `clean_slot_rows` -/

section

/-! Literal selected and retained physical-row charts for the actual
same-copy OPEN unit, retaining every source slot and both terminal gaps. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.OpenClean
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {F R I : Type} [Fintype R] [Fintype I] {n : ℕ}
section RowCharts
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b : I)
  (B : FiniteOpenDoubleGap.Boundary n)
local notation "low" => setLength l b n
local notation "up" => setLength l b (n+2)

omit [Fintype R] [Fintype I] in
theorem clean_old_slot_row_selected (j u : Fin 2) :
    factorRow α up (oldSlots r l b B.layout (slotEquiv r l b n
      (StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (B.endpoint j) u))).1=
      freshRow (R:=R) l b B j:=by
  change factorRow α up (slotEquiv r l b (n+2)
    (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree r l b) B.layout
      (.inl ((slotEquiv r l b n).symm (slotEquiv r l b n
        (StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (B.endpoint j) u)))))).1=_
  rw [Equiv.symm_apply_apply,←slotRow_chart,StationaryGramSource.OpenClean.cleanSlotRow_selected]
  rfl

omit [Fintype R] [Fintype I] in
theorem clean_old_slot_row_not_selected
    (z : GlobalSlots (StationaryGramSource.degree (retainedDegree r l b) n))
    (hz : ¬StationaryGramSource.OpenClean.SelectedSlot (retainedDegree r l b) B z) :
    factorRow α up (oldSlots r l b B.layout (slotEquiv r l b n z)).1=
      oldRowMap (R:=R) l b B (factorRow α low (slotEquiv r l b n z).1):=by
  change factorRow α up (slotEquiv r l b (n+2)
    (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree r l b) B.layout
      (.inl ((slotEquiv r l b n).symm (slotEquiv r l b n z))))).1=_
  rw [Equiv.symm_apply_apply,←slotRow_chart,StationaryGramSource.OpenClean.cleanSlotRow_not_selected
    (retainedDegree r l b) (retainedAttachment α l b) B z hz,←slotRow_chart]
  simp only [oldRowMap,Equiv.symm_apply_apply,StationaryGramSource.OpenClean.rowEquiv_old]

omit [Fintype R] [Fintype I] in
theorem clean_new_slot_row_state (j t u : Fin 2) :
    factorRow α up (cleanNewSlots r l b B.layout (gramCorePathNewSlotEquiv B.side ((j,t),u))).1=
      if t=0 then oldRowMap (R:=R) l b B
        (factorRow α low (slotEquiv r l b n
          (StationaryGramSource.OpenClean.endpointSlot (retainedDegree r l b) (B.endpoint j) u)).1)
      else freshRow (R:=R) l b B j:=by
  change factorRow α up (slotEquiv r l b (n+2)
    (StationaryGramSource.OpenClean.cleanSlotEquiv (retainedDegree r l b) B.layout
      (.inr (gramCorePathNewSlotEquiv B.side ((j,t),u))))).1=_
  rw [←slotRow_chart,StationaryGramSource.OpenClean.cleanSlotRow_new]
  by_cases ht : t=0
  · rw [ite_eq_left ht,ite_eq_left ht,←slotRow_chart,StationaryGramSource.OpenClean.factorRow_endpoint]
    simp only [oldRowMap,Equiv.symm_apply_apply,StationaryGramSource.OpenClean.rowEquiv_old]
  · rw [ite_eq_right ht,ite_eq_right ht]
    rfl
end RowCharts
end EllipsoidFitting.Graph.MultiWalkSource.OpenClean

end
