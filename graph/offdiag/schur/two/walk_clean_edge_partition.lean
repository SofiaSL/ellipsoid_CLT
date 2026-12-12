import graph.offdiag.schur.actual.root_mass
import graph.offdiag.schur.two.walk_clean
import graph.offdiag.schur.normal.clean
import graph.offdiag.schur.clean.partner_transport

/-!
# Walk clean edge partition

This module collects the following parts, each in its own section:

- `walk_clean_interval_closure`: Cross-copy original mates prevent any mate-closed one-copy Gram interval from containing the selected old edge or either fresh edge. No generated support size or leading-deficit premise is used.
- `walk_clean_interval_slots`: The full original-slot embedding of the distinct-copy clean cell, with literal retained Gram edge formulas in both selected walks.
- `walk_clean_no_leading`: Every actual leading interval in either selected copy is a literal retained interval. Original cross-copy mates exclude its selected old edge and the fresh edge, so no new one-copy leading component i
- `walk_clean_other_no_leading`: Exact leading-interval preservation in every unchanged original copy under the distinct-copy clean insertion. No selected cross-mate or normality assumption is needed for these retained original slots
- `walk_clean_partner_transport`: Exact retained original-cell transport through a distinct-copy clean insertion. All original ports are transported literally, including ports in every unchanged copy. No row or circle hypothesis is ne
- `walk_clean_edge_partition`: Every actual upper Gram edge is either one literal retained old edge or one of the two fresh edges, exactly once. The partition is on original copy/edge indices and makes no generated-support assumpti
-/

/-! ## `walk_clean_interval_closure` -/

section

/-! Cross-copy original mates prevent any mate-closed one-copy Gram
interval from containing the selected old edge or either fresh edge.
No generated support size or leading-deficit premise is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
open StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {n k : ℕ}

omit [Fintype I] in
private theorem newSlot_left_actual (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (side : Fin 2→ Fin 2) (t u : Fin 2) :
    slotEquiv τ l s b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.slotEquiv (retainedDegree τ l s b c) p q
        (.inr (gramCorePathNewSlotEquiv side ((0,t),u))))=
      Stationary.actualGramSlot τ (setLengths l b c (n+1) (k+1)) s b
        ⟨p.val,by simpa only [setLengths_left l b c hbc (n+1) (k+1)] using p.isLt⟩
        (gramCorePathNewSlotEquiv side ((0,t),u)).1.2 := by
  apply readerSlot_ext
  · rw [slotEquiv_factor,newSlot_factor]
    change factorForward τ l b c hbc (n+1) (k+1)
      (.inr (StationaryTwoWalkSource.edgeEquiv p q (.inr 0),_))=_
    rw [StationaryTwoWalkSource.edgeEquiv_new_zero]
    rfl
  · change (gramCorePathNewSlotEquiv side ((0,t),u)).2.val=0
    simp only [gramCorePathNewSlotEquiv_apply,gramEndpointSlot]
    split_ifs <;> rfl

omit [Fintype I] in
private theorem newSlot_right_actual (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (side : Fin 2→ Fin 2) (t u : Fin 2) :
    slotEquiv τ l s b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.slotEquiv (retainedDegree τ l s b c) p q
        (.inr (gramCorePathNewSlotEquiv side ((1,t),u))))=
      Stationary.actualGramSlot τ (setLengths l b c (n+1) (k+1)) s c
        ⟨q.val,by simpa only [setLengths_right] using q.isLt⟩
        (gramCorePathNewSlotEquiv side ((1,t),u)).1.2 := by
  apply readerSlot_ext
  · rw [slotEquiv_factor,newSlot_factor]
    change factorForward τ l b c hbc (n+1) (k+1)
      (.inr (StationaryTwoWalkSource.edgeEquiv p q (.inr 1),_))=_
    rw [StationaryTwoWalkSource.edgeEquiv_new_one]
    rfl
  · change (gramCorePathNewSlotEquiv side ((1,t),u)).2.val=0
    simp only [gramCorePathNewSlotEquiv_apply,gramEndpointSlot]
    split_ifs <;> rfl

 omit [Fintype I] in
 theorem actual_closed_avoids_cross_mate (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (P : RawPairing τ l s) (b c : I) (hbc : b≠c) (e : Fin (l b)) (f : Fin (l c))
    (u v : Fin 4) (hm : P.val (Stationary.actualGramSlot τ l s b e u)=
      Stationary.actualGramSlot τ l s c f v)
    (J : Site (l b))
    (hJ : Closed (Stationary.retainedDegree τ l s b) J ((Stationary.actualCopyRawEquiv τ l s b).symm P)) :
    ¬(∃i : Fin J.length,edge J i=e) := by
  rintro ⟨i,hi⟩
  obtain ⟨j,w,hw⟩:=Stationary.actualCopyClosed_mate_in_copy τ l s P b J hJ i u
  rw [hi,hm] at hw
  have hf:=congrArg Sigma.fst hw
  have he:=congrArg Sigma.fst (Sum.inl.inj hf)
  exact hbc he.symm

 omit [Fintype I] in
 theorem selected_old_left_not_closed (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)
    (J : Site (setLengths l b c n k b))
    (hJ : Closed (Stationary.retainedDegree τ (setLengths l b c n k) s b) J
      ((Stationary.actualCopyRawEquiv τ (setLengths l b c n k) s b).symm
        (rawPairingEquiv τ l s b c hbc n k P))) :
    ¬(∃i : Fin J.length,edge J i=⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩) := by
  obtain ⟨v,hv⟩:=hP 0 0
  have hm:=rawPairingEquiv_mate τ l s b c hbc n k P
    (StationaryTwoWalkSource.selectedSlot (retainedDegree τ l s b c) e f side 0 0)
  rw [hv] at hm
  exact actual_closed_avoids_cross_mate τ (setLengths l b c n k) s _ b c hbc _ _ _ _ hm J hJ

 omit [Fintype I] in
 theorem selected_old_right_not_closed (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)
    (J : Site (setLengths l b c n k c))
    (hJ : Closed (Stationary.retainedDegree τ (setLengths l b c n k) s c) J
      ((Stationary.actualCopyRawEquiv τ (setLengths l b c n k) s c).symm
        (rawPairingEquiv τ l s b c hbc n k P))) :
    ¬(∃i : Fin J.length,edge J i=⟨f.val,by simpa only [setLengths_right] using f.isLt⟩) := by
  obtain ⟨v,hv⟩:=hP 1 0
  have hm:=rawPairingEquiv_mate τ l s b c hbc n k P
    (StationaryTwoWalkSource.selectedSlot (retainedDegree τ l s b c) e f side 1 0)
  rw [hv] at hm
  exact actual_closed_avoids_cross_mate τ (setLengths l b c n k) s _ c b hbc.symm _ _ _ _ hm J hJ

 omit [Fintype I] in
 theorem fresh_left_not_closed (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
    (J : Site (setLengths l b c (n+1) (k+1) b))
    (hJ : Closed (Stationary.retainedDegree τ (setLengths l b c (n+1) (k+1)) s b) J
      ((Stationary.actualCopyRawEquiv τ (setLengths l b c (n+1) (k+1)) s b).symm
        (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
          (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)))) :
    ¬(∃i : Fin J.length,edge J i=⟨p.val,by simpa only [setLengths_left l b c hbc (n+1) (k+1)] using p.isLt⟩) := by
  let r:=retainedDegree τ l s b c
  let z : GramCorePathNewCoordinates:=((0,0),0)
  have hm:=rawPairingEquiv_mate τ l s b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert r p q side π P)
    (StationaryTwoWalkSource.slotEquiv r p q (.inr (gramCorePathNewSlotEquiv side z)))
  rw [StationaryTwoWalkSource.rawInsert_new,gramCorePathNewRawPairing_apply] at hm
  dsimp only [z] at hm
  change _=(slotEquiv τ l s b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.slotEquiv r p q (.inr (gramCorePathNewSlotEquiv side ((1,0),π 0))))) at hm
  rw [newSlot_left_actual,newSlot_right_actual] at hm
  exact actual_closed_avoids_cross_mate τ (setLengths l b c (n+1) (k+1)) s _ b c hbc _ _ _ _ hm J hJ

 omit [Fintype I] in
 theorem fresh_right_not_closed (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
    (J : Site (setLengths l b c (n+1) (k+1) c))
    (hJ : Closed (Stationary.retainedDegree τ (setLengths l b c (n+1) (k+1)) s c) J
      ((Stationary.actualCopyRawEquiv τ (setLengths l b c (n+1) (k+1)) s c).symm
        (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
          (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)))) :
    ¬(∃i : Fin J.length,edge J i=⟨q.val,by simpa only [setLengths_right] using q.isLt⟩) := by
  let r:=retainedDegree τ l s b c
  let z : GramCorePathNewCoordinates:=((1,0),0)
  have hm:=rawPairingEquiv_mate τ l s b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert r p q side π P)
    (StationaryTwoWalkSource.slotEquiv r p q (.inr (gramCorePathNewSlotEquiv side z)))
  rw [StationaryTwoWalkSource.rawInsert_new,gramCorePathNewRawPairing_apply] at hm
  dsimp only [z] at hm
  change _=(slotEquiv τ l s b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.slotEquiv r p q (.inr (gramCorePathNewSlotEquiv side ((0,0),π.symm 0))))) at hm
  rw [newSlot_right_actual,newSlot_left_actual] at hm
  exact actual_closed_avoids_cross_mate τ (setLengths l b c (n+1) (k+1)) s _ c b hbc.symm _ _ _ _ hm J hJ

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_interval_slots` -/

section

/-! The full original-slot embedding of the distinct-copy clean cell,
with literal retained Gram edge formulas in both selected walks. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type} [Fintype I] {n k : ℕ}

omit [Fintype I] in
noncomputable def oldSlots (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1)) :
    GlobalSlots (sectorDegree τ (setLengths l b c n k) s)↪
      GlobalSlots (sectorDegree τ (setLengths l b c (n+1) (k+1)) s) :=
  (slotEquiv τ l s b c hbc n k).symm.toEmbedding.trans
    ((Function.Embedding.inl.trans (StationaryTwoWalkSource.slotEquiv (retainedDegree τ l s b c) p q).toEmbedding).trans
      (slotEquiv τ l s b c hbc (n+1) (k+1)).toEmbedding)

 omit [Fintype I] in
 theorem oldSlots_chart (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree τ l s b c) n k)) :
    oldSlots τ l s b c hbc p q (slotEquiv τ l s b c hbc n k z)=
      slotEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.slotEquiv (retainedDegree τ l s b c) p q (.inl z)) := by
  simp only [oldSlots,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply,
    Function.Embedding.inl_apply]

 omit [Fintype I] in
 theorem oldSlots_mate (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
    (z : GlobalSlots (sectorDegree τ (setLengths l b c n k) s)) :
    (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)).val
        (oldSlots τ l s b c hbc p q z)=
      oldSlots τ l s b c hbc p q ((rawPairingEquiv τ l s b c hbc n k P).val z) := by
  obtain ⟨w,rfl⟩:=(slotEquiv τ l s b c hbc n k).surjective z
  rw [oldSlots_chart,rawPairingEquiv_mate,StationaryTwoWalkSource.rawInsert_old,
    rawPairingEquiv_mate,oldSlots_chart]

 omit [Fintype I] in
 theorem oldSlots_left_gram (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1)) (e : Fin n) (u : Fin 4) :
    oldSlots τ l s b c hbc p q
      (Stationary.actualGramSlot τ (setLengths l b c n k) s b
        ⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩ u)=
      Stationary.actualGramSlot τ (setLengths l b c (n+1) (k+1)) s b
        ⟨(p.succAbove e).val,by
          simpa only [setLengths_left l b c hbc (n+1) (k+1)] using (p.succAbove e).isLt⟩ u := by
  let z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree τ l s b c) n k):=
    ⟨.inr (.inl e,u),⟨0,by change 0<1;omega⟩⟩
  have hz : slotEquiv τ l s b c hbc n k z=
      Stationary.actualGramSlot τ (setLengths l b c n k) s b
        ⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩ u := rfl
  rw [←hz,oldSlots_chart]
  rfl

 omit [Fintype I] in
 theorem oldSlots_right_gram (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1)) (e : Fin k) (u : Fin 4) :
    oldSlots τ l s b c hbc p q
      (Stationary.actualGramSlot τ (setLengths l b c n k) s c
        ⟨e.val,by simpa only [setLengths_right] using e.isLt⟩ u)=
      Stationary.actualGramSlot τ (setLengths l b c (n+1) (k+1)) s c
        ⟨(q.succAbove e).val,by simpa only [setLengths_right] using (q.succAbove e).isLt⟩ u := by
  let z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree τ l s b c) n k):=
    ⟨.inr (.inr e,u),⟨0,by change 0<1;omega⟩⟩
  have hz : slotEquiv τ l s b c hbc n k z=
      Stationary.actualGramSlot τ (setLengths l b c n k) s c
        ⟨e.val,by simpa only [setLengths_right] using e.isLt⟩ u := rfl
  rw [←hz,oldSlots_chart]
  rfl

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_no_leading` -/

section

/-! Every actual leading interval in either selected copy is a literal
retained interval. Original cross-copy mates exclude its selected old
edge and the fresh edge, so no new one-copy leading component is hidden
by clean paired insertion. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {n k : ℕ}

private theorem endpointIndex_bounds {n : ℕ} (e : Fin n) (s : Fin 2) :
    e.val≤(StationaryTwoWalkSource.endpointIndex e s).val ∧
      (StationaryTwoWalkSource.endpointIndex e s).val≤ e.val+1 := by
  unfold StationaryTwoWalkSource.endpointIndex
  split_ifs <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

 omit [Fintype I] in
 theorem clean_left_noLeading_iff (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2)
    (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)
    (hp : Stationary.ActualCopyProper τ (setLengths l b c n k) s
      (rawPairingEquiv τ l s b c hbc n k P) b)
    (hp' : Stationary.ActualCopyProper τ (setLengths l b c (n+1) (k+1)) s
      (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) b) :
    Stationary.ActualCopyNoLeading τ (setLengths l b c (n+1) (k+1)) s
      (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) b hp'↔
      Stationary.ActualCopyNoLeading τ (setLengths l b c n k) s
        (rawPairingEquiv τ l s b c hbc n k P) b hp := by
  let lo:=setLengths l b c n k
  let up:=setLengths l b c (n+1) (k+1)
  let p:=StationaryTwoWalkSource.endpointIndex e (side 0)
  let q:=StationaryTwoWalkSource.endpointIndex f (side 1)
  let H:=oldSlots τ l s b c hbc p q
  have hlen : up b=lo b+1 := by simp only [up,lo,setLengths_left l b c hbc]
  let cut : Fin (lo b+1):=⟨p.val,by simpa only [lo,setLengths_left l b c hbc] using p.isLt⟩
  refine Stationary.actualGap_noLeading_iff τ lo up s b _ _ H hlen cut
    (oldSlots_mate τ l s b c hbc p q side π P) ?_ ?_ ?_ hp hp'
  · intro g u
    let g' : Fin n:=⟨g.val,by simpa only [lo,setLengths_left l b c hbc] using g.isLt⟩
    let eg : Fin (lo b):=⟨g'.val,by simpa only [lo,setLengths_left l b c hbc] using g'.isLt⟩
    let eg' : Fin (up b):=⟨(p.succAbove g').val,by
      simpa only [up,setLengths_left l b c hbc] using (p.succAbove g').isLt⟩
    have he : eg=g := Fin.ext rfl
    have he' : eg'=Fin.cast hlen.symm (cut.succAbove g) := by
      apply Fin.ext
      simp only [eg',Fin.val_cast,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,
        g',cut]
      split_ifs <;> rfl
    have hh:=oldSlots_left_gram τ l s b c hbc p q g' u
    change H (Stationary.actualGramSlot τ lo s b eg u)=
      Stationary.actualGramSlot τ up s b eg' u at hh
    rw [he,he'] at hh
    exact hh
  · intro J hJ
    have hx:=selected_old_left_not_closed τ l s b c hbc e f side P hP J hJ
    have hn : ¬(J.start≤ e.val ∧ e.val< J.stop) := by
      intro hz
      apply hx
      exact (exists_edge_iff J _).mpr hz
    have hb:=endpointIndex_bounds e (side 0)
    change J.stop≤ p.val ∨ p.val≤ J.start
    change e.val≤ p.val ∧ p.val≤ e.val+1 at hb
    omega
  · intro K hK
    have hx:=fresh_left_not_closed τ l s b c hbc p q side π P K hK
    intro hz
    apply hx
    exact (exists_edge_iff K _).mpr hz

 omit [Fintype I] in
 theorem clean_right_noLeading_iff (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2)
    (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree τ l s b c) e f side P)
    (hp : Stationary.ActualCopyProper τ (setLengths l b c n k) s
      (rawPairingEquiv τ l s b c hbc n k P) c)
    (hp' : Stationary.ActualCopyProper τ (setLengths l b c (n+1) (k+1)) s
      (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) c) :
    Stationary.ActualCopyNoLeading τ (setLengths l b c (n+1) (k+1)) s
      (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) c hp'↔
      Stationary.ActualCopyNoLeading τ (setLengths l b c n k) s
        (rawPairingEquiv τ l s b c hbc n k P) c hp := by
  let lo:=setLengths l b c n k
  let up:=setLengths l b c (n+1) (k+1)
  let p:=StationaryTwoWalkSource.endpointIndex e (side 0)
  let q:=StationaryTwoWalkSource.endpointIndex f (side 1)
  let H:=oldSlots τ l s b c hbc p q
  have hlen : up c=lo c+1 := by simp only [up,lo,setLengths_right l b c]
  let cut : Fin (lo c+1):=⟨q.val,by simpa only [lo,setLengths_right l b c] using q.isLt⟩
  refine Stationary.actualGap_noLeading_iff τ lo up s c _ _ H hlen cut
    (oldSlots_mate τ l s b c hbc p q side π P) ?_ ?_ ?_ hp hp'
  · intro g u
    let g' : Fin k:=⟨g.val,by simpa only [lo,setLengths_right l b c] using g.isLt⟩
    let eg : Fin (lo c):=⟨g'.val,by simpa only [lo,setLengths_right l b c] using g'.isLt⟩
    let eg' : Fin (up c):=⟨(q.succAbove g').val,by
      simpa only [up,setLengths_right l b c] using (q.succAbove g').isLt⟩
    have he : eg=g := Fin.ext rfl
    have he' : eg'=Fin.cast hlen.symm (cut.succAbove g) := by
      apply Fin.ext
      simp only [eg',Fin.val_cast,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,
        g',cut]
      split_ifs <;> rfl
    have hh:=oldSlots_right_gram τ l s b c hbc p q g' u
    change H (Stationary.actualGramSlot τ lo s c eg u)=
      Stationary.actualGramSlot τ up s c eg' u at hh
    rw [he,he'] at hh
    exact hh
  · intro J hJ
    have hx:=selected_old_right_not_closed τ l s b c hbc e f side P hP J hJ
    have hn : ¬(J.start≤ f.val ∧ f.val< J.stop) := by
      intro hz
      apply hx
      exact (exists_edge_iff J _).mpr hz
    have hb:=endpointIndex_bounds f (side 1)
    change J.stop≤ q.val ∨ q.val≤ J.start
    change f.val≤ q.val ∧ q.val≤ f.val+1 at hb
    omega
  · intro K hK
    have hx:=fresh_right_not_closed τ l s b c hbc p q side π P K hK
    intro hz
    apply hx
    exact (exists_edge_iff K _).mpr hz

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_other_no_leading` -/

section

/-! Exact leading-interval preservation in every unchanged original
copy under the distinct-copy clean insertion. No selected cross-mate or
normality assumption is needed for these retained original slots. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite StationaryGramSource.LeadingInterval
variable {I : Type} [Fintype I] {n k : ℕ}

omit [Fintype I] in
private theorem otherOriginalSlot_ext {τ : I → FramedShape} {l : I → ℕ} {s : I → Fin 2}
    (x y : GlobalSlots (sectorDegree τ l s)) (hf : x.1=y.1) (ho : x.2.val=y.2.val) : x=y:=by
  rcases x with ⟨f,a⟩
  rcases y with ⟨g,b⟩
  change f=g at hf
  subst g
  have h : a=b:=Fin.ext ho
  subst b
  rfl

omit [Fintype I] in
private theorem slotEquiv_other_gram (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (n k : ℕ) (j : I) (hjb : j≠b) (hjc : j≠c)
    (e : Fin (l j)) (u : Fin 4) :
    slotEquiv τ l s b c hbc n k
      ⟨.inl (.inl ⟨j,.inr (⟨e.val,by simpa only [setLengths_other l b c j 0 0 hjb hjc] using e.isLt⟩,u)⟩),
        ⟨0,by change 0<1;omega⟩⟩=
      Stationary.actualGramSlot τ (setLengths l b c n k) s j
        ⟨e.val,by simpa only [setLengths_other l b c j n k hjb hjc] using e.isLt⟩ u:=by
  apply otherOriginalSlot_ext
  · rw [slotEquiv_factor]
    dsimp only [factorEquiv]
    simp only [Equiv.coe_fn_mk,factorForward,dite_eq_right hjb,dite_eq_right hjc]
    rfl
  · rfl

 omit [Fintype I] in
 theorem oldSlots_other_gram (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (j : I) (hjb : j≠b) (hjc : j≠c) (e : Fin (l j)) (u : Fin 4) :
    oldSlots τ l s b c hbc p q
      (Stationary.actualGramSlot τ (setLengths l b c n k) s j
        ⟨e.val,by simpa only [setLengths_other l b c j n k hjb hjc] using e.isLt⟩ u)=
      Stationary.actualGramSlot τ (setLengths l b c (n+1) (k+1)) s j
        ⟨e.val,by simpa only [setLengths_other l b c j (n+1) (k+1) hjb hjc] using e.isLt⟩ u:=by
  rw [←slotEquiv_other_gram τ l s b c hbc n k j hjb hjc e u,oldSlots_chart]
  let f : RetainedFactor τ l b c:=.inl ⟨j,.inr
    (⟨e.val,by simpa only [setLengths_other l b c j 0 0 hjb hjc] using e.isLt⟩,u)⟩
  let a : Fin (retainedDegree τ l s b c f):=⟨0,by change 0<1;omega⟩
  change slotEquiv τ l s b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.slotEquiv (retainedDegree τ l s b c) p q (.inl ⟨.inl f,a⟩))=_
  exact (congrArg (slotEquiv τ l s b c hbc (n+1) (k+1))
    (StationaryTwoWalkSource.slotEquiv_source (retainedDegree τ l s b c) p q f a)).trans
      (slotEquiv_other_gram τ l s b c hbc (n+1) (k+1) j hjb hjc e u)

 omit [Fintype I] in
 theorem cleanOtherLengthEq (l : I→ℕ) (b c j : I) (hjb : j≠b) (hjc : j≠c) :
    setLengths l b c n k j=setLengths l b c (n+1) (k+1) j:=
  (setLengths_other l b c j n k hjb hjc).trans
    (setLengths_other l b c j (n+1) (k+1) hjb hjc).symm

private theorem castSiteLength {a b : ℕ} (h : a=b) (J : Site a) :
    (siteLengthCast h J).length=J.length:=by cases h;rfl

 omit [Fintype I] in
 theorem clean_other_leading_iff (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
    (j : I) (hjb : j≠b) (hjc : j≠c)
    (hp : Stationary.ActualCopyProper τ (setLengths l b c n k) s
      (rawPairingEquiv τ l s b c hbc n k P) j)
    (hp' : Stationary.ActualCopyProper τ (setLengths l b c (n+1) (k+1)) s
      (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)) j)
    (J : Site (setLengths l b c n k j)) :
    Stationary.ActualCopyLeading τ (setLengths l b c (n+1) (k+1)) s
      (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)) j hp'
      (siteLengthCast (cleanOtherLengthEq (n:=n) (k:=k) l b c j hjb hjc) J)↔
      Stationary.ActualCopyLeading τ (setLengths l b c n k) s
        (rawPairingEquiv τ l s b c hbc n k P) j hp J:=by
  let lo:=setLengths l b c n k
  let up:=setLengths l b c (n+1) (k+1)
  let h:=cleanOtherLengthEq (n:=n) (k:=k) l b c j hjb hjc
  let K:=siteLengthCast h J
  let hL:=castSiteLength h J
  apply Stationary.actualInterval_leading_iff τ lo up s j j _ _
    (oldSlots τ l s b c hbc p q) J K hL _
    (oldSlots_mate τ l s b c hbc p q side π P) hp hp'
  intro z
  let w:=gramWickSlotLengthCast hL z
  let e : Fin (l j):=⟨(edge J w.1.1).val,by
    have hh:=(edge J w.1.1).isLt
    simpa only [lo,setLengths_other l b c j n k hjb hjc] using hh⟩
  have hRet:=oldSlots_other_gram τ l s b c hbc p q j hjb hjc e w.1.2
  have hlo : (⟨e.val,by simpa only [lo,setLengths_other l b c j n k hjb hjc] using e.isLt⟩ : Fin (lo j))=
      edge J w.1.1:=Fin.ext rfl
  have he : edge K z.1.1=
      (⟨e.val,by simpa only [up,setLengths_other l b c j (n+1) (k+1) hjb hjc] using e.isLt⟩ : Fin (up j)):=by
    apply Fin.ext
    change K.start+z.1.1.val=J.start+w.1.1.val
    rw [siteLengthCast_start]
    exact congrArg (fun a : ℕ=>J.start+a) (gramWickSlotLengthCast_edge_val hL z).symm
  have hu : z.1.2=w.1.2:=(gramWickSlotLengthCast_port hL z).symm
  exact (congrArg₂ (Stationary.actualGramSlot τ up s j) he hu).trans
    (hRet.symm.trans (congrArg (fun a=>oldSlots τ l s b c hbc p q
      (Stationary.actualGramSlot τ lo s j a w.1.2)) hlo))

 omit [Fintype I] in
 theorem clean_other_noLeading_iff (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
    (j : I) (hjb : j≠b) (hjc : j≠c)
    (hp : Stationary.ActualCopyProper τ (setLengths l b c n k) s
      (rawPairingEquiv τ l s b c hbc n k P) j)
    (hp' : Stationary.ActualCopyProper τ (setLengths l b c (n+1) (k+1)) s
      (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)) j) :
    Stationary.ActualCopyNoLeading τ (setLengths l b c (n+1) (k+1)) s
      (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P)) j hp'↔
      Stationary.ActualCopyNoLeading τ (setLengths l b c n k) s
        (rawPairingEquiv τ l s b c hbc n k P) j hp:=by
  constructor
  · intro hno J hJ
    exact hno (siteLengthCast (cleanOtherLengthEq (n:=n) (k:=k) l b c j hjb hjc) J)
      ((clean_other_leading_iff τ l s b c hbc p q side π P j hjb hjc hp hp' J).mpr hJ)
  · intro hno K hK
    let h:=cleanOtherLengthEq (n:=n) (k:=k) l b c j hjb hjc
    let J:=siteLengthCast h.symm K
    have he : siteLengthCast h J=K:=siteLengthCast_apply_symm h K
    have hJ:=(clean_other_leading_iff τ l s b c hbc p q side π P j hjb hjc hp hp' J).mp (he.symm ▸ hK)
    exact hno J hJ

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_partner_transport` -/

section

/-! Exact retained original-cell transport through a distinct-copy
clean insertion. All original ports are transported literally, including
ports in every unchanged copy. No row or circle hypothesis is needed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
open InitialWrapHermite
variable {I : Type} [Fintype I] {n k : ℕ}

noncomputable def cleanOldEdgeFiber (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (j : I) :
    Fin (setLengths l b c n k j)↪Fin (setLengths l b c (n+1) (k+1) j) := by
  by_cases hjb : j=b
  · subst j
    exact (finCongr (setLengths_left l b c hbc n k)).toEmbedding.trans
      (p.succAboveEmb.trans (finCongr (setLengths_left l b c hbc (n+1) (k+1)).symm).toEmbedding)
  · by_cases hjc : j=c
    · subst j
      exact (finCongr (setLengths_right l b c n k)).toEmbedding.trans
        (q.succAboveEmb.trans (finCongr (setLengths_right l b c (n+1) (k+1)).symm).toEmbedding)
    · exact (finCongr ((setLengths_other l b c j n k hjb hjc).trans
        (setLengths_other l b c j (n+1) (k+1) hjb hjc).symm)).toEmbedding

noncomputable def cleanOldEdge (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) :
    OriginalGramEdge (setLengths l b c n k)↪OriginalGramEdge (setLengths l b c (n+1) (k+1)) :=
  Function.Embedding.sigmaMap (Function.Embedding.refl I) (cleanOldEdgeFiber l b c hbc p q)

omit [Fintype I] in
@[simp] theorem cleanOldEdge_left (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (e : Fin n) :
    cleanOldEdge l b c hbc p q
      ⟨b,⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩⟩=
      ⟨b,⟨(p.succAbove e).val,by
        simpa only [setLengths_left l b c hbc (n+1) (k+1)] using (p.succAbove e).isLt⟩⟩ := by
  change (⟨b,cleanOldEdgeFiber l b c hbc p q b
    ⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩⟩ :
      OriginalGramEdge (setLengths l b c (n+1) (k+1)))=_
  simp only [cleanOldEdgeFiber]
  rfl

omit [Fintype I] in
@[simp] theorem cleanOldEdge_right (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (e : Fin k) :
    cleanOldEdge l b c hbc p q
      ⟨c,⟨e.val,by simpa only [setLengths_right l b c n k] using e.isLt⟩⟩=
      ⟨c,⟨(q.succAbove e).val,by
        simpa only [setLengths_right l b c (n+1) (k+1)] using (q.succAbove e).isLt⟩⟩ := by
  change (⟨c,cleanOldEdgeFiber l b c hbc p q c
    ⟨e.val,by simpa only [setLengths_right l b c n k] using e.isLt⟩⟩ :
      OriginalGramEdge (setLengths l b c (n+1) (k+1)))=_
  simp only [cleanOldEdgeFiber,dite_eq_right (Ne.symm hbc)
    ]
  rfl

omit [Fintype I] in
@[simp] theorem cleanOldEdge_other (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (j : I) (hjb : j≠b) (hjc : j≠c) (e : Fin (l j)) :
    cleanOldEdge l b c hbc p q
      ⟨j,⟨e.val,by simpa only [setLengths_other l b c j n k hjb hjc] using e.isLt⟩⟩=
      ⟨j,⟨e.val,by simpa only [setLengths_other l b c j (n+1) (k+1) hjb hjc] using e.isLt⟩⟩ := by
  change (⟨j,cleanOldEdgeFiber l b c hbc p q j
    ⟨e.val,by simpa only [setLengths_other l b c j n k hjb hjc] using e.isLt⟩⟩ :
      OriginalGramEdge (setLengths l b c (n+1) (k+1)))=_
  simp only [cleanOldEdgeFiber,dite_eq_right hjb,dite_eq_right hjc,Equiv.toEmbedding_apply]
  rfl

omit [Fintype I] in
theorem oldSlots_edge (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (a : OriginalGramEdge (setLengths l b c n k)) (u t : Fin 2) :
    oldSlots τ l s b c hbc p q (gramEdgeSlot τ (setLengths l b c n k) s a u t)=
      gramEdgeSlot τ (setLengths l b c (n+1) (k+1)) s (cleanOldEdge l b c hbc p q a) u t := by
  rcases a with ⟨j,e⟩
  let w : Fin 4:=⟨u.val+2*t.val,by have hu:=u.isLt;have ht:=t.isLt;omega⟩
  by_cases hjb : j=b
  · subst j
    let e0 : Fin n:=⟨e.val,by simpa only [setLengths_left l b c hbc n k] using e.isLt⟩
    have he : (⟨b,e⟩ : OriginalGramEdge (setLengths l b c n k))=
        ⟨b,⟨e0.val,by simpa only [setLengths_left l b c hbc n k] using e0.isLt⟩⟩:=rfl
    rw [he,cleanOldEdge_left]
    exact oldSlots_left_gram τ l s b c hbc p q e0 w
  · by_cases hjc : j=c
    · subst j
      let e0 : Fin k:=⟨e.val,by simpa only [setLengths_right l b c n k] using e.isLt⟩
      have he : (⟨c,e⟩ : OriginalGramEdge (setLengths l b c n k))=
          ⟨c,⟨e0.val,by simpa only [setLengths_right l b c n k] using e0.isLt⟩⟩:=rfl
      rw [he,cleanOldEdge_right]
      exact oldSlots_right_gram τ l s b c hbc p q e0 w
    · let e0 : Fin (l j):=⟨e.val,by simpa only [setLengths_other l b c j n k hjb hjc] using e.isLt⟩
      have he : (⟨j,e⟩ : OriginalGramEdge (setLengths l b c n k))=
          ⟨j,⟨e0.val,by simpa only [setLengths_other l b c j n k hjb hjc] using e0.isLt⟩⟩:=rfl
      rw [he,cleanOldEdge_other l b c hbc p q j hjb hjc]
      exact oldSlots_other_gram τ l s b c hbc p q j hjb hjc e0 w

omit [Fintype I] in
theorem clean_cleanGramPartner_iff (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree τ l s b c) n k)
    (a d : OriginalGramEdge (setLengths l b c n k)) :
    CleanGramPartner τ (setLengths l b c (n+1) (k+1)) s
      (rawPairingEquiv τ l s b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree τ l s b c) p q side π P))
      (cleanOldEdge l b c hbc p q a) (cleanOldEdge l b c hbc p q d)↔
      CleanGramPartner τ (setLengths l b c n k) s (rawPairingEquiv τ l s b c hbc n k P) a d :=
  cleanGramPartner_transport_iff τ _ _ s _ _ (oldSlots τ l s b c hbc p q)
    (cleanOldEdge l b c hbc p q) (oldSlots_edge τ l s b c hbc p q)
    (oldSlots_mate τ l s b c hbc p q side π P) a d

end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end

/-! ## `walk_clean_edge_partition` -/

section

/-! Every actual upper Gram edge is either one literal retained old
edge or one of the two fresh edges, exactly once. The partition is on
original copy/edge indices and makes no generated-support assumption. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk
variable {I : Type} [Fintype I] {n k : ℕ}

noncomputable def cleanFreshEdge (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (j : Fin 2) :
    OriginalGramEdge (setLengths l b c (n+1) (k+1)) :=
  if j=0 then ⟨b,⟨p.val,by simpa only [setLengths_left l b c hbc] using p.isLt⟩⟩
    else ⟨c,⟨q.val,by simpa only [setLengths_right] using q.isLt⟩⟩

omit [Fintype I] in
@[simp] theorem cleanFreshEdge_zero (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) : cleanFreshEdge l b c hbc p q 0=
      ⟨b,⟨p.val,by simpa only [setLengths_left l b c hbc] using p.isLt⟩⟩:=by
  simp only [cleanFreshEdge,ite_true]
omit [Fintype I] in
@[simp] theorem cleanFreshEdge_one (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) : cleanFreshEdge l b c hbc p q 1=
      ⟨c,⟨q.val,by simpa only [setLengths_right] using q.isLt⟩⟩:=by
  simp only [cleanFreshEdge,show (1 : Fin 2)≠0 by decide,ite_false]

omit [Fintype I] in
theorem cleanFreshEdge_injective (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) : Function.Injective (cleanFreshEdge l b c hbc p q) := by
  intro j i he
  fin_cases j <;> fin_cases i
  · rfl
  · change cleanFreshEdge l b c hbc p q (0 : Fin 2)=cleanFreshEdge l b c hbc p q (1 : Fin 2) at he
    rw [cleanFreshEdge_zero,cleanFreshEdge_one] at he
    have hc : b=c:=congrArg Sigma.fst he
    exact (hbc hc).elim
  · change cleanFreshEdge l b c hbc p q (1 : Fin 2)=cleanFreshEdge l b c hbc p q (0 : Fin 2) at he
    rw [cleanFreshEdge_zero,cleanFreshEdge_one] at he
    have hc : c=b:=congrArg Sigma.fst he
    exact (hbc hc.symm).elim
  · rfl

omit [Fintype I] in
theorem cleanOldEdge_ne_fresh (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (a : OriginalGramEdge (setLengths l b c n k)) (j : Fin 2) :
    cleanOldEdge l b c hbc p q a≠cleanFreshEdge l b c hbc p q j := by
  intro he
  fin_cases j
  · change cleanOldEdge l b c hbc p q a=cleanFreshEdge l b c hbc p q (0 : Fin 2) at he
    rw [cleanFreshEdge_zero] at he
    have hc : a.1=b:=by
      have hh:=congrArg Sigma.fst he
      change a.1=b at hh
      exact hh
    rcases a with ⟨i,e⟩
    change i=b at hc
    subst i
    let e0 : Fin n:=⟨e.val,by simpa only [setLengths_left l b c hbc] using e.isLt⟩
    have ha : (⟨b,e⟩ : OriginalGramEdge (setLengths l b c n k))=
        ⟨b,⟨e0.val,by simpa only [setLengths_left l b c hbc] using e0.isLt⟩⟩:=rfl
    rw [ha,cleanOldEdge_left] at he
    exact Fin.succAbove_ne p e0 (Fin.ext (congrArg (fun a : OriginalGramEdge _=>a.2.val) he))
  · change cleanOldEdge l b c hbc p q a=cleanFreshEdge l b c hbc p q (1 : Fin 2) at he
    rw [cleanFreshEdge_one] at he
    have hc : a.1=c:=by
      have hh:=congrArg Sigma.fst he
      change a.1=c at hh
      exact hh
    rcases a with ⟨i,e⟩
    change i=c at hc
    subst i
    let e0 : Fin k:=⟨e.val,by simpa only [setLengths_right] using e.isLt⟩
    have ha : (⟨c,e⟩ : OriginalGramEdge (setLengths l b c n k))=
        ⟨c,⟨e0.val,by simpa only [setLengths_right] using e0.isLt⟩⟩:=rfl
    rw [ha,cleanOldEdge_right] at he
    exact Fin.succAbove_ne q e0 (Fin.ext (congrArg (fun a : OriginalGramEdge _=>a.2.val) he))

omit [Fintype I] in
theorem cleanEdgeSum_injective (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) :
    Function.Injective (Sum.elim (cleanOldEdge l b c hbc p q) (cleanFreshEdge l b c hbc p q)) := by
  intro x y he
  cases x with
  | inl a=>
    cases y with
    | inl d=>exact congrArg Sum.inl ((cleanOldEdge l b c hbc p q).injective he)
    | inr j=>exact (cleanOldEdge_ne_fresh l b c hbc p q a j he).elim
  | inr j=>
    cases y with
    | inl a=>exact (cleanOldEdge_ne_fresh l b c hbc p q a j he.symm).elim
    | inr i=>exact congrArg Sum.inr (cleanFreshEdge_injective l b c hbc p q he)

omit [Fintype I] in
theorem cleanEdgeSum_surjective (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) :
    Function.Surjective (Sum.elim (cleanOldEdge l b c hbc p q) (cleanFreshEdge l b c hbc p q)) := by
  rintro ⟨j,z⟩
  by_cases hjb : j=b
  · subst j
    let z0 : Fin (n+1):=⟨z.val,by simpa only [setLengths_left l b c hbc] using z.isLt⟩
    by_cases hz : z0=p
    · refine ⟨.inr 0,?_⟩
      change cleanFreshEdge l b c hbc p q 0=⟨b,z⟩
      rw [cleanFreshEdge_zero]
      exact congrArg (Sigma.mk b) (Fin.ext (congrArg (fun v : Fin (n+1)=>v.val) hz.symm))
    · obtain ⟨e,he⟩:=Fin.exists_succAbove_eq hz
      refine ⟨.inl ⟨b,⟨e.val,by simpa only [setLengths_left l b c hbc] using e.isLt⟩⟩,?_⟩
      change cleanOldEdge l b c hbc p q ⟨b,_⟩=⟨b,z⟩
      rw [cleanOldEdge_left]
      exact congrArg (Sigma.mk b) (Fin.ext (congrArg (fun v : Fin (n+1)=>v.val) he))
  · by_cases hjc : j=c
    · subst j
      let z0 : Fin (k+1):=⟨z.val,by simpa only [setLengths_right] using z.isLt⟩
      by_cases hz : z0=q
      · refine ⟨.inr 1,?_⟩
        change cleanFreshEdge l b c hbc p q 1=⟨c,z⟩
        rw [cleanFreshEdge_one]
        exact congrArg (Sigma.mk c) (Fin.ext (congrArg (fun v : Fin (k+1)=>v.val) hz.symm))
      · obtain ⟨e,he⟩:=Fin.exists_succAbove_eq hz
        refine ⟨.inl ⟨c,⟨e.val,by simpa only [setLengths_right] using e.isLt⟩⟩,?_⟩
        change cleanOldEdge l b c hbc p q ⟨c,_⟩=⟨c,z⟩
        rw [cleanOldEdge_right]
        exact congrArg (Sigma.mk c) (Fin.ext (congrArg (fun v : Fin (k+1)=>v.val) he))
    · let e : Fin (l j):=⟨z.val,by simpa only [setLengths_other l b c j (n+1) (k+1) hjb hjc] using z.isLt⟩
      refine ⟨.inl ⟨j,⟨e.val,by simpa only [setLengths_other l b c j n k hjb hjc] using e.isLt⟩⟩,?_⟩
      exact cleanOldEdge_other l b c hbc p q j hjb hjc e

noncomputable def cleanOriginalEdgeEquiv (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) :
    OriginalGramEdge (setLengths l b c n k)⊕Fin 2≃OriginalGramEdge (setLengths l b c (n+1) (k+1)):=
  Equiv.ofBijective (Sum.elim (cleanOldEdge l b c hbc p q) (cleanFreshEdge l b c hbc p q))
    ⟨cleanEdgeSum_injective l b c hbc p q,cleanEdgeSum_surjective l b c hbc p q⟩

omit [Fintype I] in
@[simp] theorem cleanOriginalEdgeEquiv_old (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (a : OriginalGramEdge (setLengths l b c n k)) :
    cleanOriginalEdgeEquiv l b c hbc p q (.inl a)=cleanOldEdge l b c hbc p q a:=rfl
omit [Fintype I] in
@[simp] theorem cleanOriginalEdgeEquiv_new (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (j : Fin 2) :
    cleanOriginalEdgeEquiv l b c hbc p q (.inr j)=cleanFreshEdge l b c hbc p q j:=rfl
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.TwoWalk

end
