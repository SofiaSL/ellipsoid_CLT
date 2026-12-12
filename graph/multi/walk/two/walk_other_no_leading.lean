import graph.multi.walk.gap_no_leading
import graph.multi.walk.two.walk_clean_end_guards
import graph.multi.walk.two.walk_clean

/-!
# Walk other no leading

This module collects the following parts, each in its own section:

- `walk_interval_closure`: Actual cross-copy mates exclude both selected old edges and fresh edges from closed one-copy intervals, with arbitrary original sources. No generated size, no-leading, or numerical independence is ass
- `walk_interval_slots`: The selected DISTINCT old slots have exactly the genuine one-gap chronology, retaining the original source identity and all four ports.
- `walk_no_leading`: The genuine selected DISTINCT insertion preserves both whole original per-walk leading domains. Cross-copy mates prove every old/fresh closure exclusion; all retained sources are arbitrary and unchang
- `walk_other_no_leading`: Every unselected walk keeps its exact closed intervals and generated local deficits under the genuine DISTINCT insertion. All retained source factors remain literal, and no global leading premise is s
-/

/-! ## `walk_interval_closure` -/

section

/-! Actual cross-copy mates exclude both selected old edges and fresh
edges from closed one-copy intervals, with arbitrary original sources.
No generated size, no-leading, or numerical independence is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite CompressedLiftGram
open StationaryGramSource.LeadingInterval
open MultiWalkSource.OpenClean (selfRaw retainedDegree intervalSlot self_closed_iff)
open CompressedLiftGram.SchurSourcePhysical.TwoWalk
  (setLengths setLengths_left setLengths_right cleanSelectedOriginalEdge_zero cleanSelectedOriginalEdge_one)
variable {F I : Type} [Fintype I] {n k : ℕ}

 omit [Fintype I] in
 theorem actual_closed_avoids_cross_mate (r : F→ℕ) (l : I→ℕ)
    (P : MultiWalkSource.RawPairing r l) (b c : I) (hbc : b≠c)
    (e : Fin (l b)) (f : Fin (l c)) (u t v s : Fin 2)
    (hm : P.val (gramSlot r l ⟨b,e⟩ u t)=gramSlot r l ⟨c,f⟩ v s)
    (J : Site (l b)) (hJ : Closed (OpenClean.retainedDegree r l b) J (selfRaw r l b P)) :
    ¬(∃i : Fin J.length,edge J i=e) := by
  rintro ⟨i,hi⟩
  let z : GramWickSlot J.length:=⟨(i,⟨u.val+2*t.val,by have hu:=u.isLt;have ht:=t.isLt;omega⟩),0⟩
  obtain ⟨w,hw⟩:=(self_closed_iff r l b P J).mp hJ z
  have hz : intervalSlot r l b J z=gramSlot r l ⟨b,e⟩ u t :=
    (show intervalSlot r l b J z=gramSlot r l ⟨b,edge J i⟩ u t from rfl).trans
      (congrArg (fun a : Fin (l b)=>gramSlot r l ⟨b,a⟩ u t) hi)
  have heq:=hw.trans ((congrArg P.val hz).trans hm)
  have hc:=congrArg (fun a : GlobalSlots (MultiWalkSource.degree r l)=>
    match a.1 with | .inl _=>none | .inr ⟨j,_⟩=>some j) heq
  exact hbc (Option.some.inj hc)

 omit [Fintype I] in
 theorem selected_old_left_not_closed (r : F→ℕ) (L : I→ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2)
    (P : StationaryTwoWalkSource.RawPairing (TwoWalk.retainedDegree r L b c) n k)
    (hP : StationaryTwoWalkSource.CrossMates (TwoWalk.retainedDegree r L b c) e f side P)
    (J : Site (setLengths L b c n k b))
    (hJ : Closed (OpenClean.retainedDegree r (setLengths L b c n k) b) J
      (selfRaw r (setLengths L b c n k) b (rawPairingEquiv r L b c hbc n k P))) :
    ¬(∃i : Fin J.length,edge J i=⟨e.val,by simpa only [setLengths_left L b c hbc n k] using e.isLt⟩) := by
  obtain ⟨v,hv⟩:=hP 0 0
  have hv' : P.val (StationaryTwoWalkSource.selectedSlot (TwoWalk.retainedDegree r L b c) e f side 0 0)=
      StationaryTwoWalkSource.selectedSlot (TwoWalk.retainedDegree r L b c) e f side 1 v:=hv
  have hm0:=rawPairingEquiv_mate r L b c hbc n k P
    (StationaryTwoWalkSource.selectedSlot (TwoWalk.retainedDegree r L b c) e f side 0 0)
  rw [hv'] at hm0
  let U:=rawPairingEquiv r L b c hbc n k P
  have hm : U.val (gramSlot r (setLengths L b c n k)
      ⟨b,⟨e.val,by simpa only [setLengths_left L b c hbc n k] using e.isLt⟩⟩ 0 (side 0))=
      gramSlot r (setLengths L b c n k)
        ⟨c,⟨f.val,by simpa only [setLengths_right L b c n k] using f.isLt⟩⟩ v (side 1) :=
    (congrArg U.val (clean_selectedSlot_actual r L b c hbc e f side 0 0)).symm.trans
      (hm0.trans (clean_selectedSlot_actual r L b c hbc e f side 1 v))
  exact actual_closed_avoids_cross_mate r (setLengths L b c n k) U b c hbc _ _ _ _ _ _ hm J hJ

 omit [Fintype I] in
 theorem selected_old_right_not_closed (r : F→ℕ) (L : I→ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2)
    (P : StationaryTwoWalkSource.RawPairing (TwoWalk.retainedDegree r L b c) n k)
    (hP : StationaryTwoWalkSource.CrossMates (TwoWalk.retainedDegree r L b c) e f side P)
    (J : Site (setLengths L b c n k c))
    (hJ : Closed (OpenClean.retainedDegree r (setLengths L b c n k) c) J
      (selfRaw r (setLengths L b c n k) c (rawPairingEquiv r L b c hbc n k P))) :
    ¬(∃i : Fin J.length,edge J i=⟨f.val,by simpa only [setLengths_right] using f.isLt⟩) := by
  obtain ⟨v,hv⟩:=hP 1 0
  have hv' : P.val (StationaryTwoWalkSource.selectedSlot (TwoWalk.retainedDegree r L b c) e f side 1 0)=
      StationaryTwoWalkSource.selectedSlot (TwoWalk.retainedDegree r L b c) e f side 0 v:=hv
  have hm0:=rawPairingEquiv_mate r L b c hbc n k P
    (StationaryTwoWalkSource.selectedSlot (TwoWalk.retainedDegree r L b c) e f side 1 0)
  rw [hv'] at hm0
  let U:=rawPairingEquiv r L b c hbc n k P
  have hm : U.val (gramSlot r (setLengths L b c n k)
      ⟨c,⟨f.val,by simpa only [setLengths_right L b c n k] using f.isLt⟩⟩ 0 (side 1))=
      gramSlot r (setLengths L b c n k)
        ⟨b,⟨e.val,by simpa only [setLengths_left L b c hbc n k] using e.isLt⟩⟩ v (side 0) :=
    (congrArg U.val (clean_selectedSlot_actual r L b c hbc e f side 1 0)).symm.trans
      (hm0.trans (clean_selectedSlot_actual r L b c hbc e f side 0 v))
  exact actual_closed_avoids_cross_mate r (setLengths L b c n k) U c b hbc.symm _ _ _ _ _ _ hm J hJ

 omit [Fintype I] in
 theorem fresh_left_not_closed (r : F→ℕ) (L : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (TwoWalk.retainedDegree r L b c) n k)
    (J : Site (setLengths L b c (n+1) (k+1) b))
    (hJ : Closed (OpenClean.retainedDegree r (setLengths L b c (n+1) (k+1)) b) J
      (selfRaw r (setLengths L b c (n+1) (k+1)) b
        (rawPairingEquiv r L b c hbc (n+1) (k+1)
          (StationaryTwoWalkSource.rawInsert (TwoWalk.retainedDegree r L b c) p q side π P)))) :
    ¬(∃i : Fin J.length,edge J i=⟨p.val,by simpa only [setLengths_left L b c hbc (n+1) (k+1)] using p.isLt⟩) := by
  let D:=TwoWalk.retainedDegree r L b c
  have hm:=rawPairingEquiv_mate r L b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert D p q side π P)
    (StationaryTwoWalkSource.slotEquiv D p q (.inr (gramCorePathNewSlotEquiv side ((0,0),0))))
  rw [StationaryTwoWalkSource.rawInsert_new,gramCorePathNewRawPairing_apply] at hm
  change _=slotEquiv r L b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.slotEquiv D p q (.inr (gramCorePathNewSlotEquiv side ((1,0),π 0)) )) at hm
  let U:=rawPairingEquiv r L b c hbc (n+1) (k+1) (StationaryTwoWalkSource.rawInsert D p q side π P)
  have hm' : U.val (gramSlot r (setLengths L b c (n+1) (k+1))
      ⟨b,Fin.cast (setLengths_left L b c hbc (n+1) (k+1)).symm p⟩ 0 (gramCorePathSidePerm (side 0) 0))=
      gramSlot r (setLengths L b c (n+1) (k+1))
        ⟨c,Fin.cast (setLengths_right L b c (n+1) (k+1)).symm q⟩ (π 0) (gramCorePathSidePerm (side 1) 0) :=
    (congrArg U.val (freshSlot_left r L b c hbc p q side 0 0)).symm.trans
      (hm.trans (freshSlot_right r L b c hbc p q side 0 (π 0)))
  exact actual_closed_avoids_cross_mate r (setLengths L b c (n+1) (k+1)) U b c hbc _ _ _ _ _ _ hm' J hJ

 omit [Fintype I] in
 theorem fresh_right_not_closed (r : F→ℕ) (L : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (TwoWalk.retainedDegree r L b c) n k)
    (J : Site (setLengths L b c (n+1) (k+1) c))
    (hJ : Closed (OpenClean.retainedDegree r (setLengths L b c (n+1) (k+1)) c) J
      (selfRaw r (setLengths L b c (n+1) (k+1)) c
        (rawPairingEquiv r L b c hbc (n+1) (k+1)
          (StationaryTwoWalkSource.rawInsert (TwoWalk.retainedDegree r L b c) p q side π P)))) :
    ¬(∃i : Fin J.length,edge J i=⟨q.val,by simpa only [setLengths_right] using q.isLt⟩) := by
  let D:=TwoWalk.retainedDegree r L b c
  have hm:=rawPairingEquiv_mate r L b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert D p q side π P)
    (StationaryTwoWalkSource.slotEquiv D p q (.inr (gramCorePathNewSlotEquiv side ((1,0),0))))
  rw [StationaryTwoWalkSource.rawInsert_new,gramCorePathNewRawPairing_apply] at hm
  change _=slotEquiv r L b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.slotEquiv D p q (.inr (gramCorePathNewSlotEquiv side ((0,0),π.symm 0)) )) at hm
  let U:=rawPairingEquiv r L b c hbc (n+1) (k+1) (StationaryTwoWalkSource.rawInsert D p q side π P)
  have hm' : U.val (gramSlot r (setLengths L b c (n+1) (k+1))
      ⟨c,Fin.cast (setLengths_right L b c (n+1) (k+1)).symm q⟩ 0 (gramCorePathSidePerm (side 1) 0))=
      gramSlot r (setLengths L b c (n+1) (k+1))
        ⟨b,Fin.cast (setLengths_left L b c hbc (n+1) (k+1)).symm p⟩ (π.symm 0) (gramCorePathSidePerm (side 0) 0) :=
    (congrArg U.val (freshSlot_right r L b c hbc p q side 0 0)).symm.trans
      (hm.trans (freshSlot_left r L b c hbc p q side 0 (π.symm 0)))
  exact actual_closed_avoids_cross_mate r (setLengths L b c (n+1) (k+1)) U c b hbc.symm _ _ _ _ _ _ hm' J hJ
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_interval_slots` -/

section

/-! The selected DISTINCT old slots have exactly the genuine one-gap
chronology, retaining the original source identity and all four ports. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite CompressedLiftGram
open MultiWalkSource.OpenClean (walkPortSlot)
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right)
variable {F I : Type} [Fintype I] {n k : ℕ}

 omit [Fintype I] in
 theorem oldSlots_left_fourPort (r : F→ℕ) (L : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (e : Fin n) (u : Fin 4) :
    oldSlots r L b c hbc p q (walkPortSlot r (setLengths L b c n k) b
      (Fin.cast (setLengths_left L b c hbc n k).symm e) u)=
      walkPortSlot r (setLengths L b c (n+1) (k+1)) b
        (Fin.cast (setLengths_left L b c hbc (n+1) (k+1)).symm (p.succAbove e)) u := by
  let z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r L b c) n k):=
    ⟨.inr (.inl e,u),⟨0,by change 0<1;omega⟩⟩
  have hz : slotEquiv r L b c hbc n k z=walkPortSlot r (setLengths L b c n k) b
      (Fin.cast (setLengths_left L b c hbc n k).symm e) u:=rfl
  rw [←hz,oldSlots_chart]
  rfl

 omit [Fintype I] in
 theorem oldSlots_right_fourPort (r : F→ℕ) (L : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (e : Fin k) (u : Fin 4) :
    oldSlots r L b c hbc p q (walkPortSlot r (setLengths L b c n k) c
      (Fin.cast (setLengths_right L b c n k).symm e) u)=
      walkPortSlot r (setLengths L b c (n+1) (k+1)) c
        (Fin.cast (setLengths_right L b c (n+1) (k+1)).symm (q.succAbove e)) u := by
  let z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r L b c) n k):=
    ⟨.inr (.inr e,u),⟨0,by change 0<1;omega⟩⟩
  have hz : slotEquiv r L b c hbc n k z=walkPortSlot r (setLengths L b c n k) c
      (Fin.cast (setLengths_right L b c n k).symm e) u:=rfl
  rw [←hz,oldSlots_chart]
  rfl

 omit [Fintype I] in
 theorem oldSlots_left_gap (r : F→ℕ) (L : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1))
    (hlen : setLengths L b c (n+1) (k+1) b=setLengths L b c n k b+1)
    (cut : Fin (setLengths L b c n k b+1)) (hcut : cut.val=p.val)
    (e : Fin (setLengths L b c n k b)) (u : Fin 4) :
    oldSlots r L b c hbc p q (walkPortSlot r (setLengths L b c n k) b e u)=
      walkPortSlot r (setLengths L b c (n+1) (k+1)) b (Fin.cast hlen.symm (cut.succAbove e)) u := by
  let e0:=Fin.cast (setLengths_left L b c hbc n k) e
  have he : Fin.cast (setLengths_left L b c hbc n k).symm e0=e:=Fin.ext rfl
  have hf : Fin.cast (setLengths_left L b c hbc (n+1) (k+1)).symm (p.succAbove e0)=
      Fin.cast hlen.symm (cut.succAbove e) := by
    apply Fin.ext
    simp only [Fin.val_cast,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,e0]
    rw [hcut]
    split_ifs <;> rfl
  exact (congrArg (oldSlots r L b c hbc p q)
    (congrArg (fun a=>walkPortSlot r (setLengths L b c n k) b a u) he)).symm.trans
      ((oldSlots_left_fourPort r L b c hbc p q e0 u).trans
        (congrArg (fun a=>walkPortSlot r (setLengths L b c (n+1) (k+1)) b a u) hf))

 omit [Fintype I] in
 theorem oldSlots_right_gap (r : F→ℕ) (L : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1))
    (hlen : setLengths L b c (n+1) (k+1) c=setLengths L b c n k c+1)
    (cut : Fin (setLengths L b c n k c+1)) (hcut : cut.val=q.val)
    (e : Fin (setLengths L b c n k c)) (u : Fin 4) :
    oldSlots r L b c hbc p q (walkPortSlot r (setLengths L b c n k) c e u)=
      walkPortSlot r (setLengths L b c (n+1) (k+1)) c (Fin.cast hlen.symm (cut.succAbove e)) u := by
  let e0:=Fin.cast (setLengths_right L b c n k) e
  have he : Fin.cast (setLengths_right L b c n k).symm e0=e:=Fin.ext rfl
  have hf : Fin.cast (setLengths_right L b c (n+1) (k+1)).symm (q.succAbove e0)=
      Fin.cast hlen.symm (cut.succAbove e) := by
    apply Fin.ext
    simp only [Fin.val_cast,Fin.succAbove,Fin.lt_def,Fin.val_castSucc,e0]
    rw [hcut]
    split_ifs <;> rfl
  exact (congrArg (oldSlots r L b c hbc p q)
    (congrArg (fun a=>walkPortSlot r (setLengths L b c n k) c a u) he)).symm.trans
      ((oldSlots_right_fourPort r L b c hbc p q e0 u).trans
        (congrArg (fun a=>walkPortSlot r (setLengths L b c (n+1) (k+1)) c a u) hf))
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_no_leading` -/

section

/-! The genuine selected DISTINCT insertion preserves both whole
original per-walk leading domains. Cross-copy mates prove every old/fresh
closure exclusion; all retained sources are arbitrary and unchanged. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite CompressedLiftGram
open StationaryGramSource.LeadingInterval
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right)
variable {F I : Type} [Fintype I] {n k : ℕ}

private theorem endpointIndex_bounds {n : ℕ} (e : Fin n) (s : Fin 2) :
    e.val≤(StationaryTwoWalkSource.endpointIndex e s).val ∧
      (StationaryTwoWalkSource.endpointIndex e s).val≤ e.val+1 := by
  unfold StationaryTwoWalkSource.endpointIndex
  split_ifs <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

 omit [Fintype I] in
 theorem clean_left_noLeadingWalk_iff (r : F→ℕ) (L : I→ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree r L b c) n k)
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree r L b c) e f side P) :
    MultiWalkSource.NoLeadingWalk r (setLengths L b c (n+1) (k+1))
      (rawPairingEquiv r L b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree r L b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) b ↔
      MultiWalkSource.NoLeadingWalk r (setLengths L b c n k) (rawPairingEquiv r L b c hbc n k P) b := by
  let lo:=setLengths L b c n k
  let up:=setLengths L b c (n+1) (k+1)
  let p:=StationaryTwoWalkSource.endpointIndex e (side 0)
  let q:=StationaryTwoWalkSource.endpointIndex f (side 1)
  let Plo:=rawPairingEquiv r L b c hbc n k P
  let Q:=rawPairingEquiv r L b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert (retainedDegree r L b c) p q side π P)
  let H:=oldSlots r L b c hbc p q
  have hlen : up b=lo b+1 := by simp only [up,lo,setLengths_left L b c hbc]
  let cut : Fin (lo b+1):=⟨p.val,by simpa only [lo,setLengths_left L b c hbc] using p.isLt⟩
  have hm (z : GlobalSlots (MultiWalkSource.degree r lo)) : Q.val (H z)=H (Plo.val z) := by
    simpa only [rawInsert,Plo,Equiv.symm_apply_apply] using oldSlots_mate r L b c hbc p q side π Plo z
  apply OpenClean.actualGap_noLeadingWalk_iff r lo up b Plo Q H hlen cut hm
    (oldSlots_left_gap r L b c hbc p q hlen cut rfl) ?_ ?_
  · intro J hJ
    have hx:=selected_old_left_not_closed r L b c hbc e f side P hP J hJ
    have hn : ¬(J.start≤ e.val ∧ e.val< J.stop) := by
      intro hz
      apply hx
      exact (exists_edge_iff J _).mpr hz
    have hb:=endpointIndex_bounds e (side 0)
    change J.stop≤ p.val ∨ p.val≤ J.start
    change e.val≤ p.val ∧ p.val≤ e.val+1 at hb
    omega
  · intro K hK hz
    have hx:=fresh_left_not_closed r L b c hbc p q side π P K hK
    apply hx
    exact (exists_edge_iff K _).mpr hz

 omit [Fintype I] in
 theorem clean_right_noLeadingWalk_iff (r : F→ℕ) (L : I→ℕ) (b c : I) (hbc : b≠c)
    (e : Fin n) (f : Fin k) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree r L b c) n k)
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree r L b c) e f side P) :
    MultiWalkSource.NoLeadingWalk r (setLengths L b c (n+1) (k+1))
      (rawPairingEquiv r L b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree r L b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P)) c ↔
      MultiWalkSource.NoLeadingWalk r (setLengths L b c n k) (rawPairingEquiv r L b c hbc n k P) c := by
  let lo:=setLengths L b c n k
  let up:=setLengths L b c (n+1) (k+1)
  let p:=StationaryTwoWalkSource.endpointIndex e (side 0)
  let q:=StationaryTwoWalkSource.endpointIndex f (side 1)
  let Plo:=rawPairingEquiv r L b c hbc n k P
  let Q:=rawPairingEquiv r L b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.rawInsert (retainedDegree r L b c) p q side π P)
  let H:=oldSlots r L b c hbc p q
  have hlen : up c=lo c+1 := by simp only [up,lo,setLengths_right]
  let cut : Fin (lo c+1):=⟨q.val,by simpa only [lo,setLengths_right] using q.isLt⟩
  have hm (z : GlobalSlots (MultiWalkSource.degree r lo)) : Q.val (H z)=H (Plo.val z) := by
    simpa only [rawInsert,Plo,Equiv.symm_apply_apply] using oldSlots_mate r L b c hbc p q side π Plo z
  apply OpenClean.actualGap_noLeadingWalk_iff r lo up c Plo Q H hlen cut hm
    (oldSlots_right_gap r L b c hbc p q hlen cut rfl) ?_ ?_
  · intro J hJ
    have hx:=selected_old_right_not_closed r L b c hbc e f side P hP J hJ
    have hn : ¬(J.start≤ f.val ∧ f.val< J.stop) := by
      intro hz
      apply hx
      exact (exists_edge_iff J _).mpr hz
    have hb:=endpointIndex_bounds f (side 1)
    change J.stop≤ q.val ∨ q.val≤ J.start
    change f.val≤ q.val ∧ q.val≤ f.val+1 at hb
    omega
  · intro K hK hz
    have hx:=fresh_right_not_closed r L b c hbc p q side π P K hK
    apply hx
    exact (exists_edge_iff K _).mpr hz
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_other_no_leading` -/

section

/-! Every unselected walk keeps its exact closed intervals and generated
local deficits under the genuine DISTINCT insertion. All retained source
factors remain literal, and no global leading premise is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite CompressedLiftGram
open StationaryGramSource.LeadingInterval
open MultiWalkSource.OpenClean (siteLengthEquiv siteLengthEquiv_start siteLengthEquiv_length intervalSlot noLeadingWalk_transport_iff)
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_other cleanOldEdge_other)
variable {F I : Type} [Fintype I] {n k : ℕ}

 omit [Fintype I] in
 theorem oldSlots_other_fourPort (r : F→ℕ) (L : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (j : I) (hjb : j≠b) (hjc : j≠c)
    (e : Fin (setLengths L b c n k j)) (u : Fin 4) :
    oldSlots r L b c hbc p q ⟨.inr ⟨j,(e,u)⟩,⟨0,by change 0<1;omega⟩⟩=
      ⟨.inr ⟨j,(Fin.cast ((setLengths_other L b c j n k hjb hjc).trans
        (setLengths_other L b c j (n+1) (k+1) hjb hjc).symm) e,u)⟩,⟨0,by change 0<1;omega⟩⟩ := by
  let hn:=(setLengths_other L b c j n k hjb hjc).trans (setLengths_other L b c j (n+1) (k+1) hjb hjc).symm
  let e0 : Fin (L j):=⟨e.val,by simpa only [setLengths_other L b c j n k hjb hjc] using e.isLt⟩
  have he : CompressedLiftGram.SchurSourcePhysical.TwoWalk.cleanOldEdge L b c hbc p q ⟨j,e⟩=
      (⟨j,Fin.cast hn e⟩ : Edge (setLengths L b c (n+1) (k+1))) :=
    cleanOldEdge_other L b c hbc p q j hjb hjc e0
  have h (v t : Fin 2) :
      oldSlots r L b c hbc p q (gramSlot r (setLengths L b c n k) ⟨j,e⟩ v t)=
        gramSlot r (setLengths L b c (n+1) (k+1)) ⟨j,Fin.cast hn e⟩ v t :=
    (oldSlots_gramSlot r L b c hbc p q ⟨j,e⟩ v t).trans
      (congrArg (fun a=>gramSlot r (setLengths L b c (n+1) (k+1)) a v t) he)
  fin_cases u
  · exact h 0 0
  · exact h 1 0
  · exact h 0 1
  · exact h 1 1

 omit [Fintype I] in
 theorem clean_other_noLeadingWalk_iff (r : F→ℕ) (L : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (k+1)) (j : I) (hjb : j≠b) (hjc : j≠c)
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : MultiWalkSource.RawPairing r (setLengths L b c n k)) :
    MultiWalkSource.NoLeadingWalk r (setLengths L b c (n+1) (k+1))
      (rawInsert r L b c hbc p q side π P) j ↔
      MultiWalkSource.NoLeadingWalk r (setLengths L b c n k) P j := by
  let lo:=setLengths L b c n k
  let up:=setLengths L b c (n+1) (k+1)
  let hn : lo j=up j:=(setLengths_other L b c j n k hjb hjc).trans
    (setLengths_other L b c j (n+1) (k+1) hjb hjc).symm
  apply noLeadingWalk_transport_iff r lo up j j P (rawInsert r L b c hbc p q side π P)
    (oldSlots r L b c hbc p q) hn ?_ (oldSlots_mate r L b c hbc p q side π P)
  intro J z
  let K:=siteLengthEquiv hn J
  let hK:=siteLengthEquiv_length hn J
  let E:=gramWickSlotLengthCast hK
  have he : edge K z.1.1=Fin.cast hn (edge J (E z).1.1) := by
    apply Fin.ext
    change K.start+z.1.1.val=J.start+(E z).1.1.val
    have hs : K.start=J.start:=siteLengthEquiv_start hn J
    rw [hs]
    exact congrArg (fun a : ℕ=>J.start+a) (gramWickSlotLengthCast_edge_val hK z).symm
  have hp : z.1.2=(E z).1.2:=(gramWickSlotLengthCast_port hK z).symm
  have hleft : intervalSlot r up j K z=
      (⟨.inr ⟨j,(Fin.cast hn (edge J (E z).1.1),(E z).1.2)⟩,⟨0,by change 0<1;omega⟩⟩ : GlobalSlots (MultiWalkSource.degree r up)) :=
    congrArg (fun eu : Fin (up j)×Fin 4=>
      (⟨.inr ⟨j,eu⟩,⟨0,by change 0<1;omega⟩⟩ : GlobalSlots (MultiWalkSource.degree r up))) (Prod.ext he hp)
  exact hleft.trans (oldSlots_other_fourPort r L b c hbc p q j hjb hjc (edge J (E z).1.1) (E z).1.2).symm
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end
