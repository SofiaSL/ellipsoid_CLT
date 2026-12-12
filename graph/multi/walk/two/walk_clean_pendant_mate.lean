import graph.multi.walk.gap_no_leading
import graph.multi.walk.two.walk_clean
import graph.multi.walk.two.walk_clean_end_guards
import graph.offdiag.schur.clean.reverse_stops
import graph.finite.row_slot_substitution_no_return
import graph.multi.walk.clean.active_pair
import graph.finite.singleton_forest_transform
import graph.finite.involution

/-!
# Walk clean pendant mate

This module collects the following parts, each in its own section:

- `walk_clean_reference`: The original raw clean insertion depends only on its actual lower and upper copy lengths, not on unused selected reference lengths.
- `walk_clean_selected_ends`: Actual selected endpoint guards and the genuine inverse stop law in the source-independent model. Lower stopping is derived from the upper last-cell stop, rather than accepted as reconstruction data.
- `walk_clean_pendant_steps`: Genuine generators of the canonical distinct-copy clean unit. The lower stops refer to actual guarded original neighbors; the reader must derive them from its upper computed last-cell stops.
- `walk_clean_pendant_components`: Actual component and all-label metadata of the genuine clean unit. This is the literal retained-source port of the checked generator proof.
- `walk_clean_pendant_mate`: Actual component and all-label metadata of the genuine clean unit. This is the literal retained-source port of the checked generator proof.
-/

/-! ## `walk_clean_reference` -/

section

/-! The original raw clean insertion depends only on its actual lower
and upper copy lengths, not on unused selected reference lengths. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths cleanOldEdge cleanOldEdgeFiber
  cleanFreshEdge cleanFreshEdge_zero cleanFreshEdge_one)
variable {F I : Type} [Fintype I] {n k : ℕ}

omit [Fintype I] in
private theorem reference_edge_ext {l : I→ℕ} {a d : Edge l}
    (hc : a.1=d.1) (hp : a.2.val=d.2.val) : a=d:=by
  rcases a with ⟨a,x⟩
  rcases d with ⟨d,y⟩
  change a=d at hc
  subst d
  exact congrArg (Sigma.mk a) (Fin.ext hp)

section Reference
variable (r : F→ℕ) (l l' : I→ℕ) (b c : I) (hbc : b≠c)
  (p : Fin (n+1)) (q : Fin (k+1))
  (hlow : setLengths l b c n k=setLengths l' b c n k)
  (hup : setLengths l b c (n+1) (k+1)=setLengths l' b c (n+1) (k+1))

include hlow hup in
omit [Fintype I] in
theorem cleanOldEdge_lengthCast (a : Edge (setLengths l b c n k)) :
    edgeLengthCast hup (cleanOldEdge l b c hbc p q a)=
      cleanOldEdge l' b c hbc p q (edgeLengthCast hlow a):=by
  apply reference_edge_ext
  · rw [edgeLengthCast_copy]
    change a.1=(edgeLengthCast hlow a).1
    rw [edgeLengthCast_copy]
  rw [edgeLengthCast_position]
  rcases a with ⟨j,a⟩
  change (cleanOldEdgeFiber l b c hbc p q j a).val=
    (cleanOldEdgeFiber l' b c hbc p q j (Fin.cast (congrFun hlow j) a)).val
  by_cases hjb : j=b
  · subst j
    simp only [cleanOldEdgeFiber]
    apply congrArg (fun e : Fin n=>(p.succAbove e).val)
    exact Fin.ext rfl
  · by_cases hjc : j=c
    · subst j
      simp only [cleanOldEdgeFiber,dite_eq_right (Ne.symm hbc)
        ]
      apply congrArg (fun e : Fin k=>(q.succAbove e).val)
      exact Fin.ext rfl
    · simp only [cleanOldEdgeFiber,dite_eq_right hjb,dite_eq_right hjc,Equiv.toEmbedding_apply]
      rfl

include hup in
omit [Fintype I] in
theorem cleanFreshEdge_lengthCast (j : Fin 2) :
    edgeLengthCast hup (cleanFreshEdge l b c hbc p q j)=cleanFreshEdge l' b c hbc p q j:=by
  fin_cases j
  · change edgeLengthCast hup (cleanFreshEdge l b c hbc p q (0 : Fin 2))=
      cleanFreshEdge l' b c hbc p q (0 : Fin 2)
    rw [cleanFreshEdge_zero,cleanFreshEdge_zero]
    exact congrArg (Sigma.mk b) (Fin.ext rfl)
  · change edgeLengthCast hup (cleanFreshEdge l b c hbc p q (1 : Fin 2))=
      cleanFreshEdge l' b c hbc p q (1 : Fin 2)
    rw [cleanFreshEdge_one,cleanFreshEdge_one]
    exact congrArg (Sigma.mk c) (Fin.ext rfl)

end Reference

omit [Fintype I] in
theorem oldSlots_source (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (f : F) (u : Fin (r f)) :
    oldSlots r l b c hbc p q ⟨.inl f,u⟩=⟨.inl f,u⟩:=by
  have hz : slotEquiv r l b c hbc n k
      (⟨.inl (.inl f),u⟩ : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r l b c) n k))=
        (⟨.inl f,u⟩ : GlobalSlots (degree r (setLengths l b c n k))):=rfl
  have hs:=StationaryTwoWalkSource.slotEquiv_source (retainedDegree r l b c) p q (.inl f) u
  exact (congrArg (oldSlots r l b c hbc p q) hz).symm.trans
    ((oldSlots_chart r l b c hbc p q ⟨.inl (.inl f),u⟩).trans
      ((congrArg (slotEquiv r l b c hbc (n+1) (k+1)) hs).trans rfl))

section Slots
variable (r : F→ℕ) (l l' : I→ℕ) (b c : I) (hbc : b≠c)
  (p : Fin (n+1)) (q : Fin (k+1))
  (hlow : setLengths l b c n k=setLengths l' b c n k)
  (hup : setLengths l b c (n+1) (k+1)=setLengths l' b c (n+1) (k+1))

omit [Fintype I] in
private theorem oldSlots_lengthCast_gram (a : Edge (setLengths l b c n k)) (u t : Fin 2) :
    slotLengthCast r hup (oldSlots r l b c hbc p q (gramSlot r _ a u t))=
      oldSlots r l' b c hbc p q (slotLengthCast r hlow (gramSlot r _ a u t)):=by
  rw [oldSlots_gramSlot,slotLengthCast_gramSlot,slotLengthCast_gramSlot,oldSlots_gramSlot,
    cleanOldEdge_lengthCast l l' b c hbc p q hlow hup]

omit [Fintype I] in
theorem oldSlots_lengthCast (z : GlobalSlots (degree r (setLengths l b c n k))) :
    slotLengthCast r hup (oldSlots r l b c hbc p q z)=
      oldSlots r l' b c hbc p q (slotLengthCast r hlow z):=by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f=>
    change Fin (r f) at v
    change slotLengthCast r hup (oldSlots r l b c hbc p q ⟨.inl f,v⟩)=
      oldSlots r l' b c hbc p q (slotLengthCast r hlow ⟨.inl f,v⟩)
    rw [oldSlots_source,slotLengthCast_source,slotLengthCast_source,oldSlots_source]
  | inr f=>
    rcases f with ⟨j,e,w⟩
    change Fin 1 at v
    have hv : v=(0 : Fin 1):=Subsingleton.elim _ _
    subst v
    fin_cases w
    · exact oldSlots_lengthCast_gram r l l' b c hbc p q hlow hup ⟨j,e⟩ 0 0
    · exact oldSlots_lengthCast_gram r l l' b c hbc p q hlow hup ⟨j,e⟩ 1 0
    · exact oldSlots_lengthCast_gram r l l' b c hbc p q hlow hup ⟨j,e⟩ 0 1
    · exact oldSlots_lengthCast_gram r l l' b c hbc p q hlow hup ⟨j,e⟩ 1 1

include hup in
omit [Fintype I] in
theorem cleanNewSlots_lengthCast (w : GramWickSlot 2) :
    slotLengthCast r hup (cleanNewSlots r l b c hbc p q w)=cleanNewSlots r l' b c hbc p q w:=by
  obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩:=(gramCorePathNewSlotEquiv (fun _=>0)).surjective w
  rw [cleanNewSlots_state,slotLengthCast_gramSlot,cleanNewSlots_state,
    cleanFreshEdge_lengthCast l l' b c hbc p q hup]
end Slots

noncomputable def cleanSlotPartitionEquiv (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) :
    GlobalSlots (degree r (setLengths l b c n k))⊕GramWickSlot 2≃
      GlobalSlots (degree r (setLengths l b c (n+1) (k+1))):=
  (Equiv.sumCongr (slotEquiv r l b c hbc n k).symm (Equiv.refl _)).trans
    ((StationaryTwoWalkSource.slotEquiv (retainedDegree r l b c) p q).trans
      (slotEquiv r l b c hbc (n+1) (k+1)))

omit [Fintype I] in
@[simp] theorem cleanSlotPartitionEquiv_old (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (z : GlobalSlots (degree r (setLengths l b c n k))) :
    cleanSlotPartitionEquiv r l b c hbc p q (.inl z)=oldSlots r l b c hbc p q z:=rfl
omit [Fintype I] in
@[simp] theorem cleanSlotPartitionEquiv_new (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (w : GramWickSlot 2) :
    cleanSlotPartitionEquiv r l b c hbc p q (.inr w)=cleanNewSlots r l b c hbc p q w:=rfl

omit [Fintype I] in
theorem cleanNewSlots_mate (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : MultiWalkSource.RawPairing r (setLengths l b c n k)) (w : GramWickSlot 2) :
    (rawInsert r l b c hbc p q side π P).val (cleanNewSlots r l b c hbc p q w)=
      cleanNewSlots r l b c hbc p q ((gramCorePathNewRawPairing side π).val w):=by
  change (rawPairingEquiv r l b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert (retainedDegree r l b c) p q side π
      ((rawPairingEquiv r l b c hbc n k).symm P))).val
      (slotEquiv r l b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.slotEquiv (retainedDegree r l b c) p q (.inr w)))=_
  rw [rawPairingEquiv_mate,StationaryTwoWalkSource.rawInsert_new]
  rfl

omit [Fintype I] in
theorem rawInsert_lengthCast (r : F→ℕ) (l l' : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (hlow : setLengths l b c n k=setLengths l' b c n k)
    (hup : setLengths l b c (n+1) (k+1)=setLengths l' b c (n+1) (k+1))
    (P : MultiWalkSource.RawPairing r (setLengths l b c n k)) :
    rawLengthCast r hup (rawInsert r l b c hbc p q side π P)=
      rawInsert r l' b c hbc p q side π (rawLengthCast r hlow P):=by
  apply Wick.Pairing.ext
  intro z
  obtain ⟨z,rfl⟩:=(slotLengthCast r hup).surjective z
  obtain ⟨x,rfl⟩:=(cleanSlotPartitionEquiv r l b c hbc p q).surjective z
  cases x with
  | inl z=>
    rw [cleanSlotPartitionEquiv_old,rawLengthCast_mate,oldSlots_mate,
      oldSlots_lengthCast r l l' b c hbc p q hlow hup,
      oldSlots_lengthCast r l l' b c hbc p q hlow hup,oldSlots_mate,rawLengthCast_mate]
  | inr w=>
    rw [cleanSlotPartitionEquiv_new,rawLengthCast_mate,cleanNewSlots_mate,
      cleanNewSlots_lengthCast r l l' b c hbc p q hup,
      cleanNewSlots_lengthCast r l l' b c hbc p q hup,cleanNewSlots_mate]
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_clean_selected_ends` -/

section

/-! Actual selected endpoint guards and the genuine inverse stop law
in the source-independent model. Lower stopping is derived from the
upper last-cell stop, rather than accepted as reconstruction data. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths
  cleanSelectedOriginalEdge cleanOldEdge)
variable {F R I : Type} [Fintype R] [Fintype I] {n k : ℕ}
section SelectedGuards
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree r l b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree r l b c) e f side P)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => rawPairingEquiv r l b c hbc n k P
local notation "Q" => rawInsert r l b c hbc p q side π P₀
local notation "E" => cleanEdgeCarrierEquiv r l b c hbc p q side π P₀

omit [Fintype R] [Fintype I] in
theorem clean_selectedRow_port (j u : Fin 2) :
    cleanSelectedRow r α l b c hbc e f side j=
      factorRow α low (slotEquiv r l b c hbc n k
        (StationaryTwoWalkSource.selectedSlot (retainedDegree r l b c) e f side j u)).1 := by
  rw [cleanSelectedRow,←slotRow_chart,←slotRow_chart]
  apply congrArg (rowEquiv (R:=R) l b c hbc n k)
  unfold StationaryTwoWalkSource.selectedSlot
  rw [StationaryTwoWalkSource.factorRow_endpoint,StationaryTwoWalkSource.factorRow_endpoint]

include hP

omit [Fintype R] in
omit [Fintype I] in
theorem clean_selected_end_row_charts (a : CleanEdge r low P₀) (j : Fin 2)
    (ha : a.val=cleanSelectedOriginalEdge l b c hbc e f j) :
    cleanCellEndRow (R:=R) r low P₀ (a,side j)=cleanSelectedRow r α l b c hbc e f side j ∧
    cleanCellEndRow (R:=R) r low P₀ (cleanCellEndMate r low P₀ (a,side j))=
      cleanSelectedRow r α l b c hbc e f side j.rev ∧
    cleanCellEndRow (R:=R) r up Q (E (.inl a),side j)=freshRow (R:=R) l b c hbc e f j ∧
    cleanCellEndRow (R:=R) r up Q (cleanCellEndMate r up Q (E (.inl a),side j))=
      freshRow (R:=R) l b c hbc e f j.rev := by
  obtain ⟨v,hv⟩:=hP j 0
  have hrev : (if j=0 then (1 : Fin 2) else 0)=j.rev:=by fin_cases j <;> rfl
  have hz : slotEquiv r l b c hbc n k
      (StationaryTwoWalkSource.selectedSlot (retainedDegree r l b c) e f side j 0)=
        gramSlot r low a.val 0 (side j):=by
    rw [clean_selectedSlot_actual,←ha]
  have hm : (P₀).val (gramSlot r low a.val 0 (side j))=
      slotEquiv r l b c hbc n k
        (StationaryTwoWalkSource.selectedSlot (retainedDegree r l b c) e f side j.rev v) := by
    have h:=rawPairingEquiv_mate r l b c hbc n k P
      (StationaryTwoWalkSource.selectedSlot (retainedDegree r l b c) e f side j 0)
    rw [hz,hv,hrev] at h
    exact h
  have hl : cleanCellEndRow (R:=R) r low P₀ (a,side j)=cleanSelectedRow r α l b c hbc e f side j := by
    have h:=congrArg (fun z : GlobalSlots (degree r low)=>factorRow α low z.1) hz
    rw [gramSlot_row] at h
    exact h.symm
  have hlm : cleanCellEndRow (R:=R) r low P₀ (cleanCellEndMate r low P₀ (a,side j))=
      cleanSelectedRow r α l b c hbc e f side j.rev := by
    rw [cleanCellEndMateRow_eq_slotMate r α low P₀ a (side j) 0,hm]
    exact (clean_selectedRow_port r α l b c hbc e f side j.rev v).symm
  have hu : cleanCellEndRow (R:=R) r up Q (E (.inl a),side j)=freshRow (R:=R) l b c hbc e f j := by
    have h:=clean_old_slot_row_selected r α l b c hbc e f side j 0
    rw [hz,oldSlots_gramSlot,gramSlot_row] at h
    exact h
  refine ⟨hl,hlm,hu,?_⟩
  calc
    cleanCellEndRow (R:=R) r up Q (cleanCellEndMate r up Q (E (.inl a),side j))=
        factorRow α up ((Q).val (gramSlot r up (E (.inl a)).val 0 (side j))).1:=
      cleanCellEndMateRow_eq_slotMate r α up Q (E (.inl a)) (side j) 0
    _=factorRow α up (oldSlots r l b c hbc p q ((P₀).val (gramSlot r low a.val 0 (side j)))).1:=by
      change factorRow α up ((Q).val (gramSlot r up (cleanOldEdge l b c hbc p q a.val) 0 (side j))).1=_
      rw [←oldSlots_gramSlot,oldSlots_mate]
    _=factorRow α up (oldSlots r l b c hbc p q (slotEquiv r l b c hbc n k
        (StationaryTwoWalkSource.selectedSlot (retainedDegree r l b c) e f side j.rev v))).1:=by rw [hm]
    _=freshRow (R:=R) l b c hbc e f j.rev:=clean_old_slot_row_selected r α l b c hbc e f side j.rev v

theorem clean_goodEnd_old_selected (a : CleanEdge r low P₀) (t : Fin 2)
    (hs : StationaryTwoWalkSource.Selected (retainedDegree r l b c) e f side
      ((slotEquiv r l b c hbc n k).symm (gramSlot r low a.val 0 t))) :
    CleanGoodEnd r α up Q (E (.inl a),t) := by
  obtain ⟨j,ha,ht⟩:=(clean_selected_end_iff r l b c hbc e f side a.val t).mp hs
  rw [ht,cleanGoodEnd_eq_rowPair]
  have h:=clean_selected_end_row_charts r α l b c hbc e f side π P hP a j ha
  rw [h.2.2.1,h.2.2.2]
  exact clean_rowPairGood_fresh r α l b c hbc e f side π P hP j

theorem clean_goodEnd_fresh_outer_selected_iff (a : CleanEdge r low P₀) (j : Fin 2)
    (ha : a.val=cleanSelectedOriginalEdge l b c hbc e f j) :
    CleanGoodEnd r α up Q (E (.inr j),gramCorePathSidePerm (side j) 0)↔
      CleanGoodEnd r α low P₀ (a,side j) := by
  rw [clean_goodEnd_fresh_outer_iff r α l b c hbc e f side π P hP j,cleanGoodEnd_eq_rowPair]
  have h:=clean_selected_end_row_charts r α l b c hbc e f side π P hP a j ha
  rw [h.1,h.2.1]

theorem clean_lower_stopped_of_fresh_stopped
    (anchor : Fin 2→ CleanEdge r low P₀)
    (ha : ∀j,(anchor j).val=cleanSelectedOriginalEdge l b c hbc e f j)
    (hstop : ∀j (d : CleanEdge r up Q),
      ¬(CleanGoodEnd r α up Q (E (.inr j),gramCorePathSidePerm (side j) 0) ∧
        gramChronologicalNeighbor up (E (.inr j)).val (side j)=some d.val)) :
    ∀j (d : CleanEdge r low P₀),
      ¬(CleanGoodEnd r α low P₀ (anchor j,side j) ∧
        gramChronologicalNeighbor low (anchor j).val (side j)=some d.val):=by
  intro j d h
  apply hstop j (E (.inl d))
  refine ⟨(clean_goodEnd_fresh_outer_selected_iff r α l b c hbc e f side π P hP
    (anchor j) j (ha j)).mpr h.1,?_⟩
  exact CompressedLiftGram.SchurSourcePhysical.TwoWalk.clean_selected_neighbor_fresh_old
    l b c hbc e f side j d.val (by simpa only [ha j] using h.2)
end SelectedGuards

end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_clean_pendant_steps` -/

section

/-! Genuine generators of the canonical distinct-copy clean unit.
The lower stops refer to actual guarded original neighbors; the reader
must derive them from its upper computed last-cell stops. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor gramChronologicalNeighbor_ne)
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths cleanSelectedOriginalEdge)
variable {F R I : Type} [Fintype R] [Fintype I] {n k : ℕ}
private theorem finTwo_zero_or_one (u : Fin 2) : u=0 ∨u=1:=by
  fin_cases u <;> simp
section Pendant
variable (ρ : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree ρ l b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree ρ l b c) e f side P)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => rawPairingEquiv ρ l b c hbc n k P
local notation "Q" => rawInsert ρ l b c hbc p q side π P₀
local notation "E" => cleanEdgeCarrierEquiv ρ l b c hbc p q side π P₀
local notation "SelectedEnd" => fun (a : CleanEdge ρ low P₀) (t : Fin 2)=>
  StationaryTwoWalkSource.Selected (retainedDegree ρ l b c) e f side
    (Equiv.symm (slotEquiv ρ l b c hbc n k) (gramSlot ρ low (Subtype.val a) 0 t))

variable (anchor : Fin 2→ CleanEdge ρ (setLengths l b c n k)
    (rawPairingEquiv ρ l b c hbc n k P))
  (ha : ∀j,(anchor j).val=cleanSelectedOriginalEdge l b c hbc e f j)
  (hstop : ∀j (d : CleanEdge ρ (setLengths l b c n k)
      (rawPairingEquiv ρ l b c hbc n k P)),
    ¬(CleanGoodEnd ρ α (setLengths l b c n k)
        (rawPairingEquiv ρ l b c hbc n k P) (anchor j,side j) ∧
      gramChronologicalNeighbor (setLengths l b c n k) (anchor j).val (side j)=some d.val))

include hP ha hstop
private theorem stopped_selected_shared_false (a d : CleanEdge ρ low P₀) (t r : Fin 2)
    (hs : SelectedEnd a t) (hG : CleanGoodEnd ρ α low P₀ (a,t))
    (hr : cleanCellEndRow (R:=R) ρ low P₀ (a,t)=cleanCellEndRow (R:=R) ρ low P₀ (d,r))
    (hne : a≠d) : False := by
  obtain ⟨j,haj,ht⟩:=(clean_selected_end_iff ρ l b c hbc e f side a.val t).mp hs
  have he : a=anchor j:=Subtype.ext (haj.trans (ha j).symm)
  have hn:=endpointRow_eq_other_edge low a.val d.val t r hr
    (fun h=>hne (Subtype.ext h))
  exact hstop j d ⟨by simpa only [he,ht] using hG,by simpa only [he,ht] using hn.1⟩

omit hstop in
private theorem selectedRow_injective : Function.Injective (cleanSelectedRow ρ α l b c hbc e f side) := by
  intro i j h
  apply (StationaryTwoWalkSource.selectedRowEmbedding (retainedDegree ρ l b c)
    (retainedAttachment α l b c) e f side).injective
  apply (rowEquiv (R:=R) l b c hbc n k).injective
  change rowEquiv (R:=R) l b c hbc n k
      (StationaryTwoWalkSource.factorRow (retainedAttachment α l b c) n k
        (StationaryTwoWalkSource.selectedSlot (retainedDegree ρ l b c) e f side i 0).1)=
    rowEquiv (R:=R) l b c hbc n k
      (StationaryTwoWalkSource.factorRow (retainedAttachment α l b c) n k
        (StationaryTwoWalkSource.selectedSlot (retainedDegree ρ l b c) e f side j 0).1)
  rw [slotRow_chart,slotRow_chart]
  exact h

omit hstop in
include α in
private theorem upper_old_selected_shared_false (a d : CleanEdge ρ low P₀) (t r : Fin 2)
    (hs : SelectedEnd a t)
    (hr : cleanCellEndRow (R:=R) ρ up Q (E (.inl a),t)=
      cleanCellEndRow (R:=R) ρ up Q (E (.inl d),r)) (hne : a≠d) : False := by
  obtain ⟨j,haj,ht⟩:=(clean_selected_end_iff ρ l b c hbc e f side a.val t).mp hs
  have hu:=(clean_selected_end_row_charts ρ α l b c hbc e f side π P hP a j haj).2.2.1
  rw [ht,hu] at hr
  by_cases hd : SelectedEnd d r
  · obtain ⟨i,hdi,hi⟩:=(clean_selected_end_iff ρ l b c hbc e f side d.val r).mp hd
    have hv:=(clean_selected_end_row_charts ρ α l b c hbc e f side π P hP d i hdi).2.2.1
    rw [hi,hv] at hr
    have hji:=freshRow_injective (R:=R) l b c hbc e f hr
    exact hne (Subtype.ext (haj.trans (by rw [hji];exact hdi.symm)))
  · have hv:=(clean_old_end_rows_not_selected ρ α l b c hbc e f side π P hP d r hd).1
    rw [hv] at hr
    exact oldRowMap_ne_fresh (R:=R) l b c hbc e f _ j hr.symm

/-- Every old chronological generator is retained, and no old generator
is introduced when the selected ends are actual stops. -/
theorem clean_pendant_old_step_iff (a d : CleanEdge ρ low P₀) :
    CleanStrandStep ρ α up Q (E (.inl a)) (E (.inl d))↔
      CleanStrandStep ρ α low P₀ a d := by
  constructor
  · intro h
    obtain ⟨t,r,hG,hr,hne⟩:=(cleanStrandStep_iff_endpoint_row ρ α up Q _ _).mp h
    have had : a≠d:=fun he=>hne (congrArg (fun z=>E (.inl z)) he)
    have hs : ¬SelectedEnd a t:=fun hs=>upper_old_selected_shared_false ρ α l b c hbc e f side π P hP anchor ha a d t r hs hr had
    have hd : ¬SelectedEnd d r:=fun hd=>upper_old_selected_shared_false ρ α l b c hbc e f side π P hP anchor ha d a r t hd hr.symm had.symm
    have haR:=(clean_old_end_rows_not_selected ρ α l b c hbc e f side π P hP a t hs).1
    have hdR:=(clean_old_end_rows_not_selected ρ α l b c hbc e f side π P hP d r hd).1
    rw [haR,hdR] at hr
    exact (cleanStrandStep_iff_endpoint_row ρ α low P₀ a d).mpr
      ⟨t,r,(clean_goodEnd_old_not_selected_iff ρ α l b c hbc e f side π P hP a t hs).mp hG,
        oldRowMap_injective (R:=R) l b c hbc e f hr,had⟩
  · intro h
    obtain ⟨t,r,hG,hr,hne⟩:=(cleanStrandStep_iff_endpoint_row ρ α low P₀ a d).mp h
    have hn:=endpointRow_eq_other_edge low a.val d.val t r hr (fun he=>hne (Subtype.ext he))
    have hD : CleanGoodEnd ρ α low P₀ (d,r):=by
      rw [hn.2]
      exact cleanGoodEnd_neighbor ρ α low P₀ t hn.1 hG
    have hs : ¬SelectedEnd a t:=fun hs=>stopped_selected_shared_false ρ α l b c hbc e f side P hP anchor ha hstop a d t r hs hG hr hne
    have hd : ¬SelectedEnd d r:=fun hd=>stopped_selected_shared_false ρ α l b c hbc e f side P hP anchor ha hstop d a r t hd hD hr.symm hne.symm
    refine (cleanStrandStep_iff_endpoint_row ρ α up Q _ _).mpr ⟨t,r,?_,?_,?_⟩
    · exact (clean_goodEnd_old_not_selected_iff ρ α l b c hbc e f side π P hP a t hs).mpr hG
    · rw [(clean_old_end_rows_not_selected ρ α l b c hbc e f side π P hP a t hs).1,
        (clean_old_end_rows_not_selected ρ α l b c hbc e f side π P hP d r hd).1,hr]
    · intro he
      exact hne (Sum.inl.inj ((E).injective he))

/-- A fresh internal endpoint attaches to its genuine selected old cell;
the outer endpoint has no continuation because the lower end stopped. -/
theorem clean_pendant_fresh_old_step_iff (j : Fin 2) (a : CleanEdge ρ low P₀) :
    CleanStrandStep ρ α up Q (E (.inr j)) (E (.inl a))↔a=anchor j := by
  constructor
  · intro h
    obtain ⟨t,r,hG,hr,hne⟩:=(cleanStrandStep_iff_endpoint_row ρ α up Q _ _).mp h
    let u : Fin 2:=(gramCorePathSidePerm (side j)).symm t
    have ht : t=gramCorePathSidePerm (side j) u:=(Equiv.apply_symm_apply _ _).symm
    rw [ht] at hr hG
    rcases finTwo_zero_or_one u with hu|hu
    · rw [hu] at hr hG
      rw [clean_fresh_end_row_state ρ α l b c hbc e f side π P j 0] at hr
      simp only [ite_true] at hr
      by_cases hs : SelectedEnd a r
      · obtain ⟨i,hai,hi⟩:=(clean_selected_end_iff ρ l b c hbc e f side a.val r).mp hs
        have hv:=(clean_selected_end_row_charts ρ α l b c hbc e f side π P hP a i hai).2.2.1
        rw [hi,hv] at hr
        exact (oldRowMap_ne_fresh (R:=R) l b c hbc e f _ _ hr).elim
      · have hv:=(clean_old_end_rows_not_selected ρ α l b c hbc e f side π P hP a r hs).1
        rw [hv] at hr
        have hrow:=oldRowMap_injective (R:=R) l b c hbc e f hr
        by_cases he : a=anchor j
        · exact he
        · have hg:=(clean_goodEnd_fresh_outer_selected_iff ρ α l b c hbc e f side π P hP (anchor j) j (ha j)).mp hG
          have hstart:=(clean_selected_end_row_charts ρ α l b c hbc e f side π P hP (anchor j) j (ha j)).1
          have hshared : cleanCellEndRow (R:=R) ρ low P₀ (anchor j,side j)=cleanCellEndRow (R:=R) ρ low P₀ (a,r):=
            hstart.trans hrow
          have hn:=endpointRow_eq_other_edge low (anchor j).val a.val (side j) r hshared
            (fun hh=>he (Subtype.ext hh).symm)
          exact (hstop j a ⟨hg,hn.1⟩).elim
    · rw [hu] at hr hG
      rw [clean_fresh_end_row_state ρ α l b c hbc e f side π P j 1] at hr
      simp only [show (1 : Fin 2)≠0 by decide,ite_false] at hr
      by_cases hs : SelectedEnd a r
      · obtain ⟨i,hai,hi⟩:=(clean_selected_end_iff ρ l b c hbc e f side a.val r).mp hs
        have hv:=(clean_selected_end_row_charts ρ α l b c hbc e f side π P hP a i hai).2.2.1
        rw [hi,hv] at hr
        have hji:=freshRow_injective (R:=R) l b c hbc e f hr
        apply Subtype.ext
        exact hai.trans (by rw [←hji];exact (ha j).symm)
      · have hv:=(clean_old_end_rows_not_selected ρ α l b c hbc e f side π P hP a r hs).1
        rw [hv] at hr
        exact (oldRowMap_ne_fresh (R:=R) l b c hbc e f _ _ hr.symm).elim
  · rintro rfl
    refine (cleanStrandStep_iff_endpoint_row ρ α up Q _ _).mpr
      ⟨gramCorePathSidePerm (side j) 1,side j,clean_goodEnd_fresh_internal ρ α l b c hbc e f side π P hP j,?_,?_⟩
    · rw [clean_fresh_end_row_state ρ α l b c hbc e f side π P j 1]
      simp only [show (1 : Fin 2)≠0 by decide,ite_false]
      exact ((clean_selected_end_row_charts ρ α l b c hbc e f side π P hP (anchor j) j (ha j)).2.2.1).symm
    · intro he
      have hh:=(E).injective he
      cases hh

/-- The two new cells are paired by the original Wick involution, but
are never chronological neighbors of one another. -/
theorem clean_pendant_fresh_step_false (i j : Fin 2) :
    ¬CleanStrandStep ρ α up Q (E (.inr i)) (E (.inr j)) := by
  intro h
  obtain ⟨t,r,hG,hr,hne⟩:=(cleanStrandStep_iff_endpoint_row ρ α up Q _ _).mp h
  let u : Fin 2:=(gramCorePathSidePerm (side i)).symm t
  let v : Fin 2:=(gramCorePathSidePerm (side j)).symm r
  have ht : t=gramCorePathSidePerm (side i) u:=(Equiv.apply_symm_apply _ _).symm
  have hv : r=gramCorePathSidePerm (side j) v:=(Equiv.apply_symm_apply _ _).symm
  rw [ht,hv,clean_fresh_end_row_state ρ α l b c hbc e f side π P i u,
    clean_fresh_end_row_state ρ α l b c hbc e f side π P j v] at hr
  have hij : i≠j:=fun he=>hne (congrArg (fun z=>E (.inr z)) he)
  rcases finTwo_zero_or_one u with hu|hu <;> rcases finTwo_zero_or_one v with hw|hw
    <;> simp only [hu,hw,ite_true,show (1 : Fin 2)≠0 by decide,ite_false] at hr
  · exact hij (selectedRow_injective ρ α l b c hbc e f side P hP anchor ha
      (oldRowMap_injective (R:=R) l b c hbc e f hr))
  · exact oldRowMap_ne_fresh (R:=R) l b c hbc e f _ _ hr
  · exact oldRowMap_ne_fresh (R:=R) l b c hbc e f _ _ hr.symm
  · exact hij (freshRow_injective (R:=R) l b c hbc e f hr)
end Pendant
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_clean_pendant_components` -/

section

/-! Actual component and all-label metadata of the genuine clean unit.
This is the literal retained-source port of the checked generator proof. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor gramChronologicalNeighbor_spec)
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left
  cleanOldEdge cleanOldEdge_left cleanFreshEdge cleanFreshEdge_zero
  cleanSelectedOriginalEdge cleanSelectedOriginalEdge_zero cleanSelectedOriginalEdge_one)
variable {F R I : Type} [Fintype R] [Fintype I] {n k : ℕ}
section Components
variable (ρ : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree ρ l b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree ρ l b c) e f side P)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => rawPairingEquiv ρ l b c hbc n k P
local notation "Q" => rawInsert ρ l b c hbc p q side π P₀
local notation "E" => cleanEdgeCarrierEquiv ρ l b c hbc p q side π P₀
local notation "Rel" => CleanStrandStep ρ α low P₀
variable (anchor : Fin 2→ CleanEdge ρ (setLengths l b c n k)
    (rawPairingEquiv ρ l b c hbc n k P))
  (ha : ∀j,(anchor j).val=cleanSelectedOriginalEdge l b c hbc e f j)
  (hstop : ∀j (d : CleanEdge ρ (setLengths l b c n k)
      (rawPairingEquiv ρ l b c hbc n k P)),
    ¬(CleanGoodEnd ρ α (setLengths l b c n k)
        (rawPairingEquiv ρ l b c hbc n k P) (anchor j,side j) ∧
      gramChronologicalNeighbor (setLengths l b c n k) (anchor j).val (side j)=some d.val))
include hP ha hstop

private theorem clean_pendant_generator_related (x y : CleanEdge ρ low P₀⊕Fin 2)
    (h : CleanStrandStep ρ α up Q (E x) (E y)) :
    (PendantComponent.upperSetoid Rel anchor).r x y := by
  cases x with
  | inl a=>
    cases y with
    | inl d=>exact Relation.EqvGen.rel _ _ (PendantComponent.Step.old
        ((clean_pendant_old_step_iff ρ α l b c hbc e f side π P hP anchor ha hstop a d).mp h))
    | inr j=>
      have he:=(clean_pendant_fresh_old_step_iff ρ α l b c hbc e f side π P hP anchor ha hstop j a).mp h.symm
      subst a
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (PendantComponent.Step.attach j))
  | inr j=>
    cases y with
    | inl a=>
      have he:=(clean_pendant_fresh_old_step_iff ρ α l b c hbc e f side π P hP anchor ha hstop j a).mp h
      subst a
      exact Relation.EqvGen.rel _ _ (PendantComponent.Step.attach j)
    | inr i=>exact (clean_pendant_fresh_step_false ρ α l b c hbc e f side π P hP anchor ha hstop j i h).elim

private theorem clean_pendant_upper_le : cleanStrandSetoid ρ α up Q≤
    Setoid.comap (E).symm (PendantComponent.upperSetoid Rel anchor) := by
  apply Setoid.eqvGen_le
  intro x y h
  exact clean_pendant_generator_related ρ α l b c hbc e f side π P hP anchor ha hstop
    ((E).symm x) ((E).symm y) (by simpa only [Equiv.apply_symm_apply] using h)

private theorem clean_pendant_lower_le : PendantComponent.upperSetoid Rel anchor≤
    Setoid.comap E (cleanStrandSetoid ρ α up Q) := by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | old h=>
    exact Relation.EqvGen.rel _ _ ((clean_pendant_old_step_iff ρ α l b c hbc e f side π P hP anchor ha hstop _ _).mpr h)
  | attach j=>
    exact Relation.EqvGen.rel _ _ ((clean_pendant_fresh_old_step_iff ρ α l b c hbc e f side π P hP anchor ha hstop j (anchor j)).mpr rfl)

/-- The real generated strand relation agrees exactly with the pendant
relation on the literal old/fresh carrier. -/
theorem clean_pendant_related_iff (x y : CleanEdge ρ low P₀⊕Fin 2) :
    (cleanStrandSetoid ρ α up Q).r (E x) (E y)↔
      (PendantComponent.upperSetoid Rel anchor).r x y := by
  constructor
  · intro h
    have hh:=clean_pendant_upper_le ρ α l b c hbc e f side π P hP anchor ha hstop h
    change (PendantComponent.upperSetoid Rel anchor).r ((E).symm (E x)) ((E).symm (E y)) at hh
    simpa only [Equiv.symm_apply_apply] using hh
  · intro h
    exact clean_pendant_lower_le ρ α l b c hbc e f side π P hP anchor ha hstop h

noncomputable def cleanPendantCarrierQuotientEquiv :
    Quotient (PendantComponent.upperSetoid Rel anchor)≃CleanStrandClass ρ α up Q:=
  PendantComponent.carrierQuotientEquiv Rel anchor (cleanStrandSetoid ρ α up Q) E
    (clean_pendant_related_iff ρ α l b c hbc e f side π P hP anchor ha hstop)

/-- Actual upper strand classes are in bijection with actual lower
strand classes, through the proved literal generator relation. -/
noncomputable def cleanPendantStrandEquiv :
    CleanStrandClass ρ α up Q≃CleanStrandClass ρ α low P₀:=
  PendantComponent.carrierClassEquiv Rel anchor (cleanStrandSetoid ρ α up Q) E
    (clean_pendant_related_iff ρ α l b c hbc e f side π P hP anchor ha hstop)

noncomputable def cleanPendantComponentEquiv (a : CleanEdge ρ low P₀) :
    CleanStrandComponent ρ α up Q (E (.inl a))≃
      CleanStrandComponent ρ α low P₀ a⊕
        {j : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor j)}:=
  PendantComponent.carrierComponentEquiv Rel anchor (cleanStrandSetoid ρ α up Q) E
    (clean_pendant_related_iff ρ α l b c hbc e f side π P hP anchor ha hstop) a

theorem clean_pendant_component_card (a : CleanEdge ρ low P₀) :
    cleanStrandLength ρ α up Q (E (.inl a))=
      cleanStrandLength ρ α low P₀ a+
        Nat.card {j : Fin 2 // (cleanStrandSetoid ρ α low P₀).r a (anchor j)}:=by
  rw [←cleanStrandComponent_card ρ α up Q (E (.inl a)),
    ←cleanStrandComponent_card ρ α low P₀ a]
  exact PendantComponent.carrierComponent_card Rel anchor (cleanStrandSetoid ρ α up Q) E
    (clean_pendant_related_iff ρ α l b c hbc e f side π P hP anchor ha hstop) a

/-- Different selected copies give genuinely different anchor classes. -/
theorem clean_pendant_selected_component_card (i : Fin 2) :
    cleanStrandLength ρ α up Q (E (.inl (anchor i)))=
      cleanStrandLength ρ α low P₀ (anchor i)+1 := by
  have hc : ∀i j,(cleanStrandSetoid ρ α low P₀).r (anchor i) (anchor j)→ i=j:=by
    intro i j h
    have hh:=cleanStrand_related_copy ρ α low P₀ h
    rw [ha i,ha j] at hh
    fin_cases i <;> fin_cases j
    · rfl
    · change (cleanSelectedOriginalEdge l b c hbc e f 0).1=(cleanSelectedOriginalEdge l b c hbc e f 1).1 at hh
      rw [cleanSelectedOriginalEdge_zero,cleanSelectedOriginalEdge_one] at hh
      exact (hbc hh).elim
    · change (cleanSelectedOriginalEdge l b c hbc e f 1).1=(cleanSelectedOriginalEdge l b c hbc e f 0).1 at hh
      rw [cleanSelectedOriginalEdge_zero,cleanSelectedOriginalEdge_one] at hh
      exact (hbc hh.symm).elim
    · rfl
  rw [←cleanStrandComponent_card ρ α up Q (E (.inl (anchor i))),
    ←cleanStrandComponent_card ρ α low P₀ (anchor i)]
  exact PendantComponent.carrierComponent_card_at_anchor Rel anchor (cleanStrandSetoid ρ α up Q) E
    (clean_pendant_related_iff ρ α l b c hbc e f side π P hP anchor ha hstop) hc i

/-- Every physical component away from the two selected original
components has exactly the same number of original clean cells. -/
theorem clean_pendant_other_component_card (a : CleanEdge ρ low P₀)
    (hother : ∀j,¬(cleanStrandSetoid ρ α low P₀).r a (anchor j)) :
    cleanStrandLength ρ α up Q (E (.inl a))=cleanStrandLength ρ α low P₀ a := by
  rw [←cleanStrandComponent_card ρ α up Q (E (.inl a)),
    ←cleanStrandComponent_card ρ α low P₀ a]
  exact PendantComponent.carrierComponent_card_other Rel anchor (cleanStrandSetoid ρ α up Q) E
    (clean_pendant_related_iff ρ α l b c hbc e f side π P hP anchor ha hstop) a hother
end Components
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_clean_pendant_mate` -/

section

/-! Actual component and all-label metadata of the genuine clean unit.
This is the literal retained-source port of the checked generator proof. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor gramChronologicalNeighbor_spec)
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left
  cleanOldEdge cleanOldEdge_left cleanFreshEdge cleanFreshEdge_zero
  cleanSelectedOriginalEdge cleanSelectedOriginalEdge_zero cleanSelectedOriginalEdge_one)
variable {F R I : Type} [Fintype R] [Fintype I] {n k : ℕ}
section Mate
variable (ρ : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree ρ l b c) n k)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree ρ l b c) e f side P)
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => rawPairingEquiv ρ l b c hbc n k P
local notation "Q" => rawInsert ρ l b c hbc p q side π P₀
local notation "E" => cleanEdgeCarrierEquiv ρ l b c hbc p q side π P₀
variable (anchor : Fin 2→ CleanEdge ρ (setLengths l b c n k)
    (rawPairingEquiv ρ l b c hbc n k P))
  (ha : ∀j,(anchor j).val=cleanSelectedOriginalEdge l b c hbc e f j)
  (hstop : ∀j (d : CleanEdge ρ (setLengths l b c n k)
      (rawPairingEquiv ρ l b c hbc n k P)),
    ¬(CleanGoodEnd ρ α (setLengths l b c n k)
        (rawPairingEquiv ρ l b c hbc n k P) (anchor j,side j) ∧
      gramChronologicalNeighbor (setLengths l b c n k) (anchor j).val (side j)=some d.val))
include hP ha hstop
local notation "C" => cleanPendantStrandEquiv ρ α l b c hbc e f side π P hP anchor ha hstop

@[simp] theorem cleanPendantStrandEquiv_old (a : CleanEdge ρ low P₀) :
    C (Quotient.mk _ (E (.inl a)))=Quotient.mk _ a:=
  PendantComponent.carrierClassEquiv_old (CleanStrandStep ρ α low P₀) anchor
    (cleanStrandSetoid ρ α up Q) E
    (clean_pendant_related_iff ρ α l b c hbc e f side π P hP anchor ha hstop) a

@[simp] theorem cleanPendantStrandEquiv_fresh (j : Fin 2) :
    C (Quotient.mk _ (E (.inr j)))=Quotient.mk _ (anchor j):=
  PendantComponent.carrierClassEquiv_fresh (CleanStrandStep ρ α low P₀) anchor
    (cleanStrandSetoid ρ α up Q) E
    (clean_pendant_related_iff ρ α l b c hbc e f side π P hP anchor ha hstop) j

omit hstop [Fintype R] in
omit [Fintype I] in
theorem clean_pendant_anchor_mate (j : Fin 2) :
    cleanMate ρ low P₀ (anchor j)=anchor j.rev := by
  obtain ⟨v,hv⟩:=hP j 0
  have hrev : (if j=0 then (1 : Fin 2) else 0)=j.rev:=by fin_cases j <;> rfl
  have hm:=rawPairingEquiv_mate ρ l b c hbc n k P
    (StationaryTwoWalkSource.selectedSlot (retainedDegree ρ l b c) e f side j 0)
  rw [hv,hrev,clean_selectedSlot_actual,clean_selectedSlot_actual,←ha j,←ha j.rev,
    cleanCellData_mates] at hm
  exact Subtype.ext (gramSlot_injective ρ low hm).1

/-- The component bijection commutes with the true Wick mate. Hence
all oriented finite run labels transport without relabeling indices. -/
theorem cleanPendantStrandEquiv_mate (z : CleanStrandClass ρ α up Q) :
    C (cleanStrandMate ρ α up Q z)=cleanStrandMate ρ α low P₀ (C z) := by
  refine PendantComponent.carrierClassEquiv_mate (CleanStrandStep ρ α low P₀) anchor
    (cleanStrandSetoid ρ α up Q) E
    (clean_pendant_related_iff ρ α l b c hbc e f side π P hP anchor ha hstop)
    (cleanMate ρ low P₀) Fin.rev (cleanStrandMate ρ α low P₀)
    (cleanStrandMate ρ α up Q) (fun _=>rfl) ?_ ?_ ?_ z
  · intro a
    exact congrArg (Quotient.mk (cleanStrandSetoid ρ α up Q))
      (cleanEdgeCarrier_mate_old ρ l b c hbc p q side π P₀ a)
  · intro j
    exact congrArg (Quotient.mk (cleanStrandSetoid ρ α up Q))
      (cleanEdgeCarrier_mate_fresh ρ l b c hbc p q side π P₀ j)
  · intro j
    exact congrArg (Quotient.mk (cleanStrandSetoid ρ α low P₀))
      (clean_pendant_anchor_mate ρ l b c hbc e f side P hP anchor ha j)

/-- All oriented run labels, with the same external finite carrier,
are transported by the genuine component/mate equivalence. -/
noncomputable def cleanPendantRunLabelsEquiv (N : ℕ) :
    CleanRunLabels ρ α low P₀ N≃CleanRunLabels ρ α up Q N:=
  PendantComponent.carrierAllLabelsEquiv (CleanStrandStep ρ α low P₀) anchor
    (cleanStrandSetoid ρ α up Q) E
    (clean_pendant_related_iff ρ α l b c hbc e f side π P hP anchor ha hstop)
    (cleanStrandMate ρ α low P₀) (cleanStrandMate ρ α up Q)
    (cleanPendantStrandEquiv_mate ρ α l b c hbc e f side π P hP anchor ha hstop)

@[simp] theorem cleanPendantRunLabelsEquiv_apply {N : ℕ} (A : CleanRunLabels ρ α low P₀ N)
    (z : CleanStrandClass ρ α up Q) :
    (cleanPendantRunLabelsEquiv ρ α l b c hbc e f side π P hP anchor ha hstop N A).val z=A.val (C z):=rfl
end Mate
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end
