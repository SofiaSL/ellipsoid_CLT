import graph.multi.walk.two.walk_clean_erasure
import graph.offdiag.schur.two.walk_clean_edge_partition
import graph.offdiag.schur.clean.partner_transport
import graph.multi.walk.clean.ends
import graph.multi.walk.selected.two_walk
import graph.stationary.two_walk_clean_row_fibers
import graph.offdiag.schur.two.walk
import graph.multi.walk.clean.length_profile

/-!
# Walk clean

This module collects the following parts, each in its own section:

- `walk_clean_retained`: Literal retained original mates in the generic two-copy chart. This gives genuine lower clean cells when the canonical reader retains the penultimate cell and its actual partner. No row kernel is assu
- `walk_clean_carrier`: Exact clean-edge carrier of the genuine distinct-copy insertion. Every old clean cell survives, both fresh edges form their actual cell, and a retained edge cannot acquire a fresh partner.
- `walk_clean_cell_data`: The actual cell involution and its two original permutations commute with the full old/fresh carrier. No generated-support premise is used.
- `walk_clean_raw_injective`: Retained original mates recover the full lower two-copy word, independently of both new endpoint and port orientations.
- `walk_clean_retained_erasure`: The actual arbitrary-upper clean restriction recovers every retained clean cell and its original port permutations. This uses the proved raw rebuild and full old/fresh carrier, without a generated-ker
- `walk_clean_row_guards`: The complete actual physical-row supports and no-return predicates through the two-copy raw unit. All retained source slots are included in the chart; numerical coincidence is unrelated to these gener
- `walk_clean_row_domain`: The exact physical-row state predicate is transported by the actual full source chart and genuine clean-cell row quotient.
-/

/-! ## `walk_clean_retained` -/

section

/-! Literal retained original mates in the generic two-copy chart.
This gives genuine lower clean cells when the canonical reader retains
the penultimate cell and its actual partner. No row kernel is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right setLengths_other cleanOldEdge cleanOldEdge_left cleanOldEdge_right cleanOldEdge_other)
variable {F I : Type} [Fintype I] {n m : ℕ}

noncomputable def oldSlots (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (m+1)) :
    GlobalSlots (MultiWalkSource.degree r (setLengths l b c n m))↪
      GlobalSlots (MultiWalkSource.degree r (setLengths l b c (n+1) (m+1))):=
  (slotEquiv r l b c hbc n m).symm.toEmbedding.trans
    ((Function.Embedding.inl.trans (StationaryTwoWalkSource.slotEquiv (retainedDegree r l b c) p q).toEmbedding).trans
      (slotEquiv r l b c hbc (n+1) (m+1)).toEmbedding)

omit [Fintype I] in
theorem oldSlots_chart (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (m+1))
    (z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r l b c) n m)) :
    oldSlots r l b c hbc p q (slotEquiv r l b c hbc n m z)=
      slotEquiv r l b c hbc (n+1) (m+1)
        (StationaryTwoWalkSource.slotEquiv (retainedDegree r l b c) p q (.inl z)):=by
  simp only [oldSlots,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply,
    Function.Embedding.inl_apply]

omit [Fintype I] in
theorem oldSlots_mate (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (m+1)) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : MultiWalkSource.RawPairing r (setLengths l b c n m))
    (z : GlobalSlots (MultiWalkSource.degree r (setLengths l b c n m))) :
    (rawInsert r l b c hbc p q side π P).val (oldSlots r l b c hbc p q z)=
      oldSlots r l b c hbc p q (P.val z):=by
  obtain ⟨Q,rfl⟩:=(rawPairingEquiv r l b c hbc n m).surjective P
  obtain ⟨w,rfl⟩:=(slotEquiv r l b c hbc n m).surjective z
  simp only [rawInsert,Equiv.symm_apply_apply]
  rw [oldSlots_chart,rawPairingEquiv_mate,StationaryTwoWalkSource.rawInsert_old,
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
private theorem slotEquiv_other_port (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (n m : ℕ) (j : I) (hjb : j≠b) (hjc : j≠c) (e : Fin (l j)) (w : Fin 4) :
    slotEquiv r l b c hbc n m
      ⟨.inl (.inr ⟨j,(⟨e.val,by simpa only [setLengths_other l b c j 0 0 hjb hjc] using e.isLt⟩,w)⟩),
        ⟨0,by change 0<1;omega⟩⟩=
      portSlot r (setLengths l b c n m)
        ⟨j,⟨e.val,by simpa only [setLengths_other l b c j n m hjb hjc] using e.isLt⟩⟩ w:=by
  apply retainedSlot_ext
  · rw [slotEquiv_factor]
    dsimp only [factorEquiv]
    simp only [Equiv.coe_fn_mk,factorForward,dite_eq_right hjb,dite_eq_right hjc]
    rfl
  · rfl

omit [Fintype I] in
private theorem oldSlots_left_port (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (m+1)) (e : Fin n) (w : Fin 4) :
    oldSlots r l b c hbc p q (portSlot r (setLengths l b c n m)
      ⟨b,⟨e.val,by simpa only [setLengths_left l b c hbc n m] using e.isLt⟩⟩ w)=
      portSlot r (setLengths l b c (n+1) (m+1))
      ⟨b,⟨(p.succAbove e).val,by simpa only [setLengths_left l b c hbc (n+1) (m+1)] using (p.succAbove e).isLt⟩⟩ w:=by
  let z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r l b c) n m):=
    ⟨.inr (.inl e,w),⟨0,by change 0<1;omega⟩⟩
  have hz : slotEquiv r l b c hbc n m z=portSlot r (setLengths l b c n m)
      ⟨b,⟨e.val,by simpa only [setLengths_left l b c hbc n m] using e.isLt⟩⟩ w:=rfl
  rw [←hz,oldSlots_chart]
  rfl

omit [Fintype I] in
private theorem oldSlots_right_port (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (m+1)) (e : Fin m) (w : Fin 4) :
    oldSlots r l b c hbc p q (portSlot r (setLengths l b c n m)
      ⟨c,⟨e.val,by simpa only [setLengths_right l b c n m] using e.isLt⟩⟩ w)=
      portSlot r (setLengths l b c (n+1) (m+1))
      ⟨c,⟨(q.succAbove e).val,by simpa only [setLengths_right l b c (n+1) (m+1)] using (q.succAbove e).isLt⟩⟩ w:=by
  let z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r l b c) n m):=
    ⟨.inr (.inr e,w),⟨0,by change 0<1;omega⟩⟩
  have hz : slotEquiv r l b c hbc n m z=portSlot r (setLengths l b c n m)
      ⟨c,⟨e.val,by simpa only [setLengths_right l b c n m] using e.isLt⟩⟩ w:=rfl
  rw [←hz,oldSlots_chart]
  rfl

omit [Fintype I] in
private theorem oldSlots_other_port (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (m+1)) (j : I) (hjb : j≠b) (hjc : j≠c) (e : Fin (l j)) (w : Fin 4) :
    oldSlots r l b c hbc p q (portSlot r (setLengths l b c n m)
      ⟨j,⟨e.val,by simpa only [setLengths_other l b c j n m hjb hjc] using e.isLt⟩⟩ w)=
      portSlot r (setLengths l b c (n+1) (m+1))
      ⟨j,⟨e.val,by simpa only [setLengths_other l b c j (n+1) (m+1) hjb hjc] using e.isLt⟩⟩ w:=by
  rw [←slotEquiv_other_port r l b c hbc n m j hjb hjc e w,oldSlots_chart]
  let f : RetainedFactor (F:=F) l b c:=.inr ⟨j,
    (⟨e.val,by simpa only [setLengths_other l b c j 0 0 hjb hjc] using e.isLt⟩,w)⟩
  let a : Fin (retainedDegree r l b c f):=⟨0,by change 0<1;omega⟩
  change slotEquiv r l b c hbc (n+1) (m+1)
    (StationaryTwoWalkSource.slotEquiv (retainedDegree r l b c) p q (.inl ⟨.inl f,a⟩))=_
  exact (congrArg (slotEquiv r l b c hbc (n+1) (m+1))
    (StationaryTwoWalkSource.slotEquiv_source (retainedDegree r l b c) p q f a)).trans
      (slotEquiv_other_port r l b c hbc (n+1) (m+1) j hjb hjc e w)

omit [Fintype I] in
theorem oldSlots_gramSlot (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (m+1)) (a : Edge (setLengths l b c n m)) (u t : Fin 2) :
    oldSlots r l b c hbc p q (gramSlot r (setLengths l b c n m) a u t)=
      gramSlot r (setLengths l b c (n+1) (m+1)) (cleanOldEdge l b c hbc p q a) u t:=by
  rcases a with ⟨j,e⟩
  let w : Fin 4:=⟨u.val+2*t.val,by have hu:=u.isLt;have ht:=t.isLt;omega⟩
  by_cases hjb : j=b
  · subst j
    let e0 : Fin n:=⟨e.val,by simpa only [setLengths_left l b c hbc n m] using e.isLt⟩
    have he : (⟨b,e⟩ : Edge (setLengths l b c n m))=
      ⟨b,⟨e0.val,by simpa only [setLengths_left l b c hbc n m] using e0.isLt⟩⟩:=rfl
    rw [he,cleanOldEdge_left]
    exact oldSlots_left_port r l b c hbc p q e0 w
  · by_cases hjc : j=c
    · subst j
      let e0 : Fin m:=⟨e.val,by simpa only [setLengths_right l b c n m] using e.isLt⟩
      have he : (⟨c,e⟩ : Edge (setLengths l b c n m))=
        ⟨c,⟨e0.val,by simpa only [setLengths_right l b c n m] using e0.isLt⟩⟩:=rfl
      rw [he,cleanOldEdge_right]
      exact oldSlots_right_port r l b c hbc p q e0 w
    · let e0 : Fin (l j):=⟨e.val,by simpa only [setLengths_other l b c j n m hjb hjc] using e.isLt⟩
      have he : (⟨j,e⟩ : Edge (setLengths l b c n m))=
        ⟨j,⟨e0.val,by simpa only [setLengths_other l b c j n m hjb hjc] using e0.isLt⟩⟩:=rfl
      rw [he,cleanOldEdge_other l b c hbc p q j hjb hjc]
      exact oldSlots_other_port r l b c hbc p q j hjb hjc e0 w

omit [Fintype I] in
theorem cleanPartner_old_iff (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (m+1)) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : MultiWalkSource.RawPairing r (setLengths l b c n m))
    (a d : Edge (setLengths l b c n m)) :
    CleanPartner r (setLengths l b c (n+1) (m+1)) (rawInsert r l b c hbc p q side π P)
      (cleanOldEdge l b c hbc p q a) (cleanOldEdge l b c hbc p q d)↔
      CleanPartner r (setLengths l b c n m) P a d:=by
  constructor
  · rintro ⟨hne,σ,η,h⟩
    exact ⟨fun he=>hne (congrArg (cleanOldEdge l b c hbc p q) he),σ,η,
      (eightMates_transport_iff P.val (rawInsert r l b c hbc p q side π P).val
        (gramSlot r (setLengths l b c n m)) (gramSlot r (setLengths l b c (n+1) (m+1)))
        (oldSlots r l b c hbc p q) (cleanOldEdge l b c hbc p q)
        (oldSlots_gramSlot r l b c hbc p q) (oldSlots_mate r l b c hbc p q side π P)
        a d σ η).mp h⟩
  · rintro ⟨hne,σ,η,h⟩
    exact ⟨fun he=>hne ((cleanOldEdge l b c hbc p q).injective he),σ,η,
      (eightMates_transport_iff P.val (rawInsert r l b c hbc p q side π P).val
        (gramSlot r (setLengths l b c n m)) (gramSlot r (setLengths l b c (n+1) (m+1)))
        (oldSlots r l b c hbc p q) (cleanOldEdge l b c hbc p q)
        (oldSlots_gramSlot r l b c hbc p q) (oldSlots_mate r l b c hbc p q side π P)
        a d σ η).mpr h⟩
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_clean_carrier` -/

section

/-! Exact clean-edge carrier of the genuine distinct-copy insertion.
Every old clean cell survives, both fresh edges form their actual cell,
and a retained edge cannot acquire a fresh partner. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths cleanOldEdge cleanFreshEdge cleanFreshEdge_zero cleanFreshEdge_one cleanFreshEdge_injective cleanOldEdge_ne_fresh cleanOriginalEdgeEquiv)
variable {F I : Type} [Fintype I] {n k : ℕ}

noncomputable def cleanNewSlots (r : F→ℕ) (l : I→ℕ)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1)) :
    GramWickSlot 2↪GlobalSlots (MultiWalkSource.degree r (setLengths l b c (n+1) (k+1))) :=
  (Function.Embedding.inr.trans (StationaryTwoWalkSource.slotEquiv (retainedDegree r l b c) p q).toEmbedding).trans
    (slotEquiv r l b c hbc (n+1) (k+1)).toEmbedding

omit [Fintype I] in
theorem oldSlots_ne_cleanNewSlots (r : F→ℕ) (l : I→ℕ)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (z : GlobalSlots (MultiWalkSource.degree r (setLengths l b c n k))) (w : GramWickSlot 2) :
    oldSlots r l b c hbc p q z≠cleanNewSlots r l b c hbc p q w := by
  intro he
  change slotEquiv r l b c hbc (n+1) (k+1)
    (StationaryTwoWalkSource.slotEquiv (retainedDegree r l b c) p q
      (.inl ((slotEquiv r l b c hbc n k).symm z)))=
    slotEquiv r l b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.slotEquiv (retainedDegree r l b c) p q (.inr w)) at he
  have hh:=(StationaryTwoWalkSource.slotEquiv (retainedDegree r l b c) p q).injective
    ((slotEquiv r l b c hbc (n+1) (k+1)).injective he)
  cases hh

omit [Fintype I] in
theorem cleanNewSlots_state (r : F→ℕ) (l : I→ℕ)
    (b c : I) (hbc : b≠c) (p : Fin (n+1)) (q : Fin (k+1))
    (side : Fin 2→ Fin 2) (j t u : Fin 2) :
    cleanNewSlots r l b c hbc p q (gramCorePathNewSlotEquiv side ((j,t),u))=
      gramSlot r (setLengths l b c (n+1) (k+1)) (cleanFreshEdge l b c hbc p q j)
        u (gramCorePathSidePerm (side j) t) := by
  fin_cases j
  · change cleanNewSlots r l b c hbc p q (gramCorePathNewSlotEquiv side ((0,t),u))=
      gramSlot r (setLengths l b c (n+1) (k+1)) (cleanFreshEdge l b c hbc p q 0)
        u (gramCorePathSidePerm (side 0) t)
    rw [cleanFreshEdge_zero]
    exact freshSlot_left r l b c hbc p q side t u
  · change cleanNewSlots r l b c hbc p q (gramCorePathNewSlotEquiv side ((1,t),u))=
      gramSlot r (setLengths l b c (n+1) (k+1)) (cleanFreshEdge l b c hbc p q 1)
        u (gramCorePathSidePerm (side 1) t)
    rw [cleanFreshEdge_one]
    exact freshSlot_right r l b c hbc p q side t u

section Carrier
variable (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (p : Fin (n+1)) (q : Fin (k+1)) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : MultiWalkSource.RawPairing r (setLengths l b c n k))
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "P₀" => P
local notation "Q" => rawInsert r l b c hbc p q side π P

omit [Fintype I] in
theorem clean_old_fresh_partner_false (a : Edge low) (j : Fin 2) :
    ¬CleanPartner r up Q (cleanOldEdge l b c hbc p q a) (cleanFreshEdge l b c hbc p q j) := by
  rintro ⟨hne,σ,η,h⟩
  let t:=(gramCorePathSidePerm (side j)).symm (η 0)
  have hf:=cleanNewSlots_state r l b c hbc p q side j t (σ 0)
  dsimp only [t] at hf
  rw [Equiv.apply_symm_apply] at hf
  have hm : oldSlots r l b c hbc p q ((P₀).val (gramSlot r low a 0 0))=
      gramSlot r up (cleanFreshEdge l b c hbc p q j) (σ 0) (η 0) := by
    calc
      oldSlots r l b c hbc p q ((P₀).val (gramSlot r low a 0 0))=
          (Q).val (oldSlots r l b c hbc p q (gramSlot r low a 0 0)):=
        (oldSlots_mate r l b c hbc p q side π P _).symm
      _=gramSlot r up (cleanFreshEdge l b c hbc p q j) (σ 0) (η 0):=by
        rw [oldSlots_gramSlot]
        exact h 0 0
  exact oldSlots_ne_cleanNewSlots r l b c hbc p q _ _ (hm.trans hf.symm)

omit [Fintype I] in
theorem clean_old_clean_iff (a : Edge low) :
    (∃d,CleanPartner r up Q (cleanOldEdge l b c hbc p q a) d)↔
      ∃d,CleanPartner r low P₀ a d := by
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨x,rfl⟩:=(cleanOriginalEdgeEquiv l b c hbc p q).surjective d
    cases x with
    | inl e=>
      change CleanPartner r up Q (cleanOldEdge l b c hbc p q a)
        (cleanOldEdge l b c hbc p q e) at hd
      exact ⟨e,(cleanPartner_old_iff r l b c hbc p q side π P a e).mp hd⟩
    | inr j=>
      change CleanPartner r up Q (cleanOldEdge l b c hbc p q a)
        (cleanFreshEdge l b c hbc p q j) at hd
      exact (clean_old_fresh_partner_false r l b c hbc p q side π P a j hd).elim
  · rintro ⟨d,hd⟩
    exact ⟨cleanOldEdge l b c hbc p q d,
      (cleanPartner_old_iff r l b c hbc p q side π P a d).mpr hd⟩

omit [Fintype I] in
theorem clean_fresh_partner :
    CleanPartner r up Q (cleanFreshEdge l b c hbc p q 0) (cleanFreshEdge l b c hbc p q 1) := by
  refine ⟨fun he=>(show (0 : Fin 2)≠1 by decide) (cleanFreshEdge_injective l b c hbc p q he),
    π,(gramCorePathSidePerm (side 0)).symm.trans (gramCorePathSidePerm (side 1)),?_⟩
  intro u t
  let t₀:=(gramCorePathSidePerm (side 0)).symm t
  have hm : (Q).val (cleanNewSlots r l b c hbc p q (gramCorePathNewSlotEquiv side ((0,t₀),u)))=
      cleanNewSlots r l b c hbc p q (gramCorePathNewSlotEquiv side ((1,t₀),π u)) := by
    change (Q).val (slotEquiv r l b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.slotEquiv (retainedDegree r l b c) p q
        (.inr (gramCorePathNewSlotEquiv side ((0,t₀),u)))))=_
    change (rawPairingEquiv r l b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree r l b c) p q side π
        ((rawPairingEquiv r l b c hbc n k).symm P))).val _=_
    rw [rawPairingEquiv_mate,StationaryTwoWalkSource.rawInsert_new,gramCorePathNewRawPairing_apply]
    simp only [gramCorePathNewMate,ite_true]
    rfl
  rw [cleanNewSlots_state,cleanNewSlots_state] at hm
  dsimp only [t₀] at hm
  rw [Equiv.apply_symm_apply] at hm
  exact hm

noncomputable def cleanEdgeCarrierForward : CleanEdge r low P₀⊕Fin 2→ CleanEdge r up Q
  | .inl a=>⟨cleanOldEdge l b c hbc p q a.val,(clean_old_clean_iff r l b c hbc p q side π P a.val).mpr a.property⟩
  | .inr j=>⟨cleanFreshEdge l b c hbc p q j,by
      fin_cases j
      · change ∃d,CleanPartner r up Q (cleanFreshEdge l b c hbc p q 0) d
        exact ⟨_,clean_fresh_partner r l b c hbc p q side π P⟩
      · change ∃d,CleanPartner r up Q (cleanFreshEdge l b c hbc p q 1) d
        exact ⟨_,CleanPartner.symm r up Q (clean_fresh_partner r l b c hbc p q side π P)⟩⟩

omit [Fintype I] in
theorem cleanEdgeCarrierForward_injective : Function.Injective (cleanEdgeCarrierForward r l b c hbc p q side π P) := by
  intro x y he
  have hv:=congrArg Subtype.val he
  cases x with
  | inl a=>
    cases y with
    | inl d=>
      exact congrArg Sum.inl (Subtype.ext ((cleanOldEdge l b c hbc p q).injective hv))
    | inr j=>exact (cleanOldEdge_ne_fresh l b c hbc p q a.val j hv).elim
  | inr j=>
    cases y with
    | inl a=>exact (cleanOldEdge_ne_fresh l b c hbc p q a.val j hv.symm).elim
    | inr i=>exact congrArg Sum.inr (cleanFreshEdge_injective l b c hbc p q hv)

omit [Fintype I] in
theorem cleanEdgeCarrierForward_surjective : Function.Surjective (cleanEdgeCarrierForward r l b c hbc p q side π P) := by
  intro a
  obtain ⟨x,hx⟩:=(cleanOriginalEdgeEquiv l b c hbc p q).surjective a.val
  cases x with
  | inl e=>
    have he : cleanOldEdge l b c hbc p q e=a.val:=hx
    have hc : ∃d,CleanPartner r up Q (cleanOldEdge l b c hbc p q e) d:=by rw [he];exact a.property
    refine ⟨.inl ⟨e,(clean_old_clean_iff r l b c hbc p q side π P e).mp hc⟩,Subtype.ext he⟩
  | inr j=>exact ⟨.inr j,Subtype.ext hx⟩

noncomputable def cleanEdgeCarrierEquiv : CleanEdge r low P₀⊕Fin 2≃CleanEdge r up Q:=
  Equiv.ofBijective (cleanEdgeCarrierForward r l b c hbc p q side π P)
    ⟨cleanEdgeCarrierForward_injective r l b c hbc p q side π P,
      cleanEdgeCarrierForward_surjective r l b c hbc p q side π P⟩
end Carrier
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_clean_cell_data` -/

section

/-! The actual cell involution and its two original permutations commute
with the full old/fresh carrier. No generated-support premise is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths cleanOldEdge cleanFreshEdge)
variable {F I : Type} [Fintype I] {n k : ℕ}
section Data
variable (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (p : Fin (n+1)) (q : Fin (k+1)) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : MultiWalkSource.RawPairing r (setLengths l b c n k))
local notation "low" => setLengths l b c n k
local notation "up" => setLengths l b c (n+1) (k+1)
local notation "P₀" => P
local notation "Q" => rawInsert r l b c hbc p q side π P
local notation "E" => cleanEdgeCarrierEquiv r l b c hbc p q side π P

omit [Fintype I] in
@[simp] theorem cleanEdgeCarrier_mate_old (a : CleanEdge r low P₀) :
    cleanMate r up Q (E (.inl a))=E (.inl (cleanMate r low P₀ a)) := by
  apply Subtype.ext
  exact CleanPartner.unique r up Q
    (cleanMate_relation r up Q (E (.inl a)))
    ((cleanPartner_old_iff r l b c hbc p q side π P a.val
      (cleanMate r low P₀ a).val).mpr (cleanMate_relation r low P₀ a))

omit [Fintype I] in
@[simp] theorem cleanEdgeCarrier_mate_fresh (j : Fin 2) :
    cleanMate r up Q (E (.inr j))=E (.inr j.rev) := by
  apply Subtype.ext
  fin_cases j
  · change (cleanMate r up Q (E (.inr 0))).val=cleanFreshEdge l b c hbc p q 1
    exact CleanPartner.unique r up Q
      (cleanMate_relation r up Q (E (.inr 0)))
      (clean_fresh_partner r l b c hbc p q side π P)
  · change (cleanMate r up Q (E (.inr 1))).val=cleanFreshEdge l b c hbc p q 0
    exact CleanPartner.unique r up Q
      (cleanMate_relation r up Q (E (.inr 1)))
      (CleanPartner.symm r up Q (clean_fresh_partner r l b c hbc p q side π P))

omit [Fintype I] in
theorem cleanEdgeCarrier_data_old (a : CleanEdge r low P₀) :
    cleanCellData r up Q (E (.inl a))=cleanCellData r low P₀ a := by
  have hm (u t : Fin 2) : (Q).val (gramSlot r up (E (.inl a)).val u t)=
      gramSlot r up (E (.inl (cleanMate r low P₀ a))).val
        ((cleanCellData r low P₀ a).1 u) ((cleanCellData r low P₀ a).2 t) := by
    change (Q).val (gramSlot r up (cleanOldEdge l b c hbc p q a.val) u t)=_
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
    (Q).val (gramSlot r up (cleanFreshEdge l b c hbc p q 0) u t)=
      gramSlot r up (cleanFreshEdge l b c hbc p q 1) (π u)
        (((gramCorePathSidePerm (side 0)).symm.trans (gramCorePathSidePerm (side 1))) t) := by
  let t₀:=(gramCorePathSidePerm (side 0)).symm t
  have hm : (Q).val (cleanNewSlots r l b c hbc p q (gramCorePathNewSlotEquiv side ((0,t₀),u)))=
      cleanNewSlots r l b c hbc p q (gramCorePathNewSlotEquiv side ((1,t₀),π u)) := by
    change (Q).val (slotEquiv r l b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.slotEquiv (retainedDegree r l b c) p q
        (.inr (gramCorePathNewSlotEquiv side ((0,t₀),u)))))=_
    change (rawPairingEquiv r l b c hbc (n+1) (k+1)
      (StationaryTwoWalkSource.rawInsert (retainedDegree r l b c) p q side π
        ((rawPairingEquiv r l b c hbc n k).symm P))).val _=_
    rw [rawPairingEquiv_mate,StationaryTwoWalkSource.rawInsert_new,gramCorePathNewRawPairing_apply]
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
    (cleanMate r up Q (E (.inr 0))).val (cleanFreshEdge l b c hbc p q 1)
    (cleanCellData r up Q (E (.inr 0))).1 (cleanCellData r up Q (E (.inr 0))).2
    π ((gramCorePathSidePerm (side 0)).symm.trans (gramCorePathSidePerm (side 1)))
    (cleanCellData_mates r up Q (E (.inr 0)))
    (cleanEdgeCarrier_fresh_mates r l b c hbc p q side π P)
  exact Prod.ext hd.2.1 hd.2.2
end Data
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_clean_raw_injective` -/

section

/-! Retained original mates recover the full lower two-copy word,
independently of both new endpoint and port orientations. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {F I : Type} [Fintype I] {n m : ℕ}

omit [Fintype I] in
theorem rawInsert_old_recover (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (m+1)) (s t : Fin 2→ Fin 2)
    (π σ : Equiv.Perm (Fin 2))
    (P Q : RawPairing r (setLengths l b c n m))
    (h : rawInsert r l b c hbc p q s π P=rawInsert r l b c hbc p q t σ Q) : P=Q:=by
  apply Wick.Pairing.ext
  intro z
  have hz:=congrArg (fun U : RawPairing r (setLengths l b c (n+1) (m+1))=>
    U.val (oldSlots r l b c hbc p q z)) h
  exact (oldSlots r l b c hbc p q).injective
    ((oldSlots_mate r l b c hbc p q s π P z).symm.trans
      (hz.trans (oldSlots_mate r l b c hbc p q t σ Q z)))

omit [Fintype I] in
theorem rawInsert_injective (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
    (p : Fin (n+1)) (q : Fin (m+1)) (s : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2)) :
    Function.Injective (rawInsert r l b c hbc p q s π):=fun P Q h=>
  rawInsert_old_recover r l b c hbc p q s s π π P Q h

end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_clean_retained_erasure` -/

section

/-! The actual arbitrary-upper clean restriction recovers every retained
clean cell and its original port permutations. This uses the proved raw
rebuild and full old/fresh carrier, without a generated-kernel premise. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
variable {F I : Type} [Fintype I]

noncomputable def cleanEdgeRawEqEquiv (r : F→ℕ) (l : I→ℕ)
    {P Q : RawPairing r l} (h : P=Q) : CleanEdge r l P≃CleanEdge r l Q:=by
  cases h
  exact Equiv.refl _

omit [Fintype I] in
@[simp] theorem cleanEdgeRawEqEquiv_val (r : F→ℕ) (l : I→ℕ)
    {P Q : RawPairing r l} (h : P=Q) (a : CleanEdge r l P) :
    (cleanEdgeRawEqEquiv r l h a).val=a.val:=by
  cases h
  rfl

omit [Fintype I] in
@[simp] theorem cleanEdgeRawEqEquiv_mate (r : F→ℕ) (l : I→ℕ)
    {P Q : RawPairing r l} (h : P=Q) (a : CleanEdge r l P) :
    cleanMate r l Q (cleanEdgeRawEqEquiv r l h a)=
      cleanEdgeRawEqEquiv r l h (cleanMate r l P a):=by
  cases h
  rfl

omit [Fintype I] in
@[simp] theorem cleanEdgeRawEqEquiv_data (r : F→ℕ) (l : I→ℕ)
    {P Q : RawPairing r l} (h : P=Q) (a : CleanEdge r l P) :
    cleanCellData r l Q (cleanEdgeRawEqEquiv r l h a)=cleanCellData r l P a:=by
  cases h
  rfl

namespace TwoWalk
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths cleanOldEdge cleanFreshEdge)
section Erased
variable {n m : ℕ} (r : F→ℕ) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (p : Fin (n+1)) (q : Fin (m+1)) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (U : MultiWalkSource.RawPairing r (setLengths l b c (n+1) (m+1)))
  (hnew : StationaryTwoWalkSource.CleanFreshMates (retainedDegree r l b c) p q side π
    ((rawPairingEquiv r l b c hbc (n+1) (m+1)).symm U))
local notation "low" => setLengths l b c n m
local notation "up" => setLengths l b c (n+1) (m+1)
local notation "P₀" => rawEraseClean r l b c hbc p q side π U hnew

noncomputable def cleanErasedCarrierEquiv :
    CleanEdge r low P₀⊕Fin 2≃CleanEdge r up U:=
  (cleanEdgeCarrierEquiv r l b c hbc p q side π P₀).trans
    (cleanEdgeRawEqEquiv r up (rawEraseClean_rebuild r l b c hbc p q side π U hnew))

local notation "E" => cleanErasedCarrierEquiv r l b c hbc p q side π U hnew

omit [Fintype I] in
@[simp] theorem cleanErasedCarrier_old_val (a : CleanEdge r low P₀) :
    (E (.inl a)).val=cleanOldEdge l b c hbc p q a.val:=by
  rw [cleanErasedCarrierEquiv,Equiv.trans_apply,cleanEdgeRawEqEquiv_val]
  rfl

omit [Fintype I] in
@[simp] theorem cleanErasedCarrier_fresh_val (j : Fin 2) :
    (E (.inr j)).val=cleanFreshEdge l b c hbc p q j:=by
  rw [cleanErasedCarrierEquiv,Equiv.trans_apply,cleanEdgeRawEqEquiv_val]
  rfl

omit [Fintype I] in
theorem cleanErasedCarrier_data_old (a : CleanEdge r low P₀) :
    cleanCellData r up U (E (.inl a))=cleanCellData r low P₀ a:=by
  rw [cleanErasedCarrierEquiv,Equiv.trans_apply,cleanEdgeRawEqEquiv_data]
  exact cleanEdgeCarrier_data_old r l b c hbc p q side π P₀ a

omit [Fintype I] in
theorem cleanErasedCarrier_mate_old (a : CleanEdge r low P₀) :
    cleanMate r up U (E (.inl a))=E (.inl (cleanMate r low P₀ a)):=by
  rw [cleanErasedCarrierEquiv,Equiv.trans_apply,cleanEdgeRawEqEquiv_mate,
    cleanEdgeCarrier_mate_old]
  rfl

omit [Fintype I] in
/-- The retained lower cell is recovered from the actual upper original
edge. Both endpoint and coordinate permutations are recovered together. -/
theorem cleanErasedCarrier_retained (z : CleanEdge r up U)
    (hz : ∀j : Fin 2,z.val≠cleanFreshEdge l b c hbc p q j) :
    ∃a : CleanEdge r low P₀,
      cleanOldEdge l b c hbc p q a.val=z.val ∧
      cleanCellData r low P₀ a=cleanCellData r up U z:=by
  obtain ⟨x,hx⟩:=(E).surjective z
  cases x with
  | inl a=>
    refine ⟨a,?_,?_⟩
    · exact (cleanErasedCarrier_old_val r l b c hbc p q side π U hnew a).symm.trans
        (congrArg Subtype.val hx)
    · rw [←hx]
      exact (cleanErasedCarrier_data_old r l b c hbc p q side π U hnew a).symm
  | inr j=>
    exact (hz j ((congrArg Subtype.val hx).symm.trans
      (cleanErasedCarrier_fresh_val r l b c hbc p q side π U hnew j))).elim
end Erased
end TwoWalk
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `walk_clean_row_guards` -/

section

/-! The complete actual physical-row supports and no-return predicates
through the two-copy raw unit. All retained source slots are included in
the chart; numerical coincidence is unrelated to these generated fibers. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {F R I : Type} [Fintype R] [Fintype I]

noncomputable def oldRowMap (l : I→ℕ) (b c : I) (hbc : b≠c) {n m : ℕ}
    (e : Fin n) (f : Fin m) :
    Row R I (setLengths l b c n m)→ Row R I (setLengths l b c (n+1) (m+1)):=fun v=>
  rowEquiv (R:=R) l b c hbc (n+1) (m+1)
    (StationaryTwoWalkSource.rowEquiv e f (.inl ((rowEquiv (R:=R) l b c hbc n m).symm v)))

noncomputable def freshRow (l : I→ℕ) (b c : I) (hbc : b≠c) {n m : ℕ}
    (e : Fin n) (f : Fin m) (j : Fin 2) : Row R I (setLengths l b c (n+1) (m+1)):=
  rowEquiv (R:=R) l b c hbc (n+1) (m+1) (StationaryTwoWalkSource.rowEquiv e f (.inr j))

noncomputable def cleanPhysicalRowEquiv (l : I→ℕ) (b c : I) (hbc : b≠c) {n m : ℕ}
    (e : Fin n) (f : Fin m) :
    Row R I (setLengths l b c n m)⊕Fin 2≃Row R I (setLengths l b c (n+1) (m+1)):=
  (Equiv.sumCongr (rowEquiv (R:=R) l b c hbc n m).symm (Equiv.refl _)).trans
    ((StationaryTwoWalkSource.rowEquiv e f).trans (rowEquiv (R:=R) l b c hbc (n+1) (m+1)))

omit [Fintype R] [Fintype I] in
theorem oldRowMap_injective (l : I→ℕ) (b c : I) (hbc : b≠c) {n m : ℕ}
    (e : Fin n) (f : Fin m) : Function.Injective (oldRowMap (R:=R) l b c hbc e f):=by
  intro v w h
  exact Sum.inl.inj ((cleanPhysicalRowEquiv (R:=R) l b c hbc e f).injective h)

omit [Fintype R] [Fintype I] in
theorem freshRow_injective (l : I→ℕ) (b c : I) (hbc : b≠c) {n m : ℕ}
    (e : Fin n) (f : Fin m) : Function.Injective (freshRow (R:=R) l b c hbc e f):=by
  intro v w h
  exact Sum.inr.inj ((cleanPhysicalRowEquiv (R:=R) l b c hbc e f).injective h)

omit [Fintype R] [Fintype I] in
theorem oldRowMap_ne_fresh (l : I→ℕ) (b c : I) (hbc : b≠c) {n m : ℕ}
    (e : Fin n) (f : Fin m) (v : Row R I (setLengths l b c n m)) (j : Fin 2) :
    oldRowMap (R:=R) l b c hbc e f v≠freshRow (R:=R) l b c hbc e f j:=by
  intro h
  change cleanPhysicalRowEquiv (R:=R) l b c hbc e f (.inl v)=
    cleanPhysicalRowEquiv (R:=R) l b c hbc e f (.inr j) at h
  have he:=(cleanPhysicalRowEquiv (R:=R) l b c hbc e f).injective h
  cases he

noncomputable def rowFiberChartEquiv (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (b c : I) (hbc : b≠c) (n m : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree r l b c) n m)
    (v : StationaryTwoWalkSource.PhysicalRow (RetainedRow (R:=R) l b c) n m) :
    StationaryTwoWalkSource.RowFiber (retainedDegree r l b c) (retainedAttachment α l b c) P v≃
      {w : Row R I (setLengths l b c n m) //
        (rowSetoid r α (setLengths l b c n m) (rawPairingEquiv r l b c hbc n m P)).r w
          (rowEquiv (R:=R) l b c hbc n m v)}:=
  Equiv.subtypeEquiv (rowEquiv (R:=R) l b c hbc n m)
    (fun w=>rowSetoid_chart_iff r α l b c hbc n m P w v)

omit [Fintype R] [Fintype I] in
theorem noReturnAt_chart (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (b c : I) (hbc : b≠c) (n m : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree r l b c) n m)
    (v : StationaryTwoWalkSource.PhysicalRow (RetainedRow (R:=R) l b c) n m) :
    RowSlotSubstitution.NoReturnAt
      (fun z : GlobalSlots (degree r (setLengths l b c n m))=>factorRow α (setLengths l b c n m) z.1)
      (rawPairingEquiv r l b c hbc n m P).val (rowEquiv (R:=R) l b c hbc n m v)↔
      RowSlotSubstitution.NoReturnAt
        (fun z : GlobalSlots (StationaryTwoWalkSource.degree (retainedDegree r l b c) n m)=>
          StationaryTwoWalkSource.factorRow (retainedAttachment α l b c) n m z.1) P.val v:=
  RowSlotSubstitution.noReturnAt_equiv P.val (rawPairingEquiv r l b c hbc n m P).val
    (slotEquiv r l b c hbc n m) (rowEquiv (R:=R) l b c hbc n m).toEmbedding _ _
    (rawPairingEquiv_mate r l b c hbc n m P)
    (fun z=>(slotRow_chart r α l b c hbc n m z).symm) v

section Inserted
variable {n m : ℕ} (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (b c : I) (hbc : b≠c)
  (e : Fin n) (f : Fin m) (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
  (P : StationaryTwoWalkSource.RawPairing (retainedDegree r l b c) n m)
  (hP : StationaryTwoWalkSource.CrossMates (retainedDegree r l b c) e f side P)
local notation "low" => setLengths l b c n m
local notation "up" => setLengths l b c (n+1) (m+1)
local notation "p" => StationaryTwoWalkSource.endpointIndex e (side 0)
local notation "q" => StationaryTwoWalkSource.endpointIndex f (side 1)
local notation "P₀" => rawPairingEquiv r l b c hbc n m P
local notation "Q₀" => StationaryTwoWalkSource.rawInsert (retainedDegree r l b c) p q side π P
local notation "Q" => rawInsert r l b c hbc p q side π P₀
include hP

omit [Fintype R] [Fintype I] in
theorem inserted_old_rowFiber_card (v : Row R I low) :
    Nat.card {w : Row R I up // (rowSetoid r α up Q).r w (oldRowMap (R:=R) l b c hbc e f v)}=
      Nat.card {w : Row R I low // (rowSetoid r α low P₀).r w v}:=by
  have hQ : Q=rawPairingEquiv r l b c hbc (n+1) (m+1) Q₀:=by
    unfold rawInsert
    rw [Equiv.symm_apply_apply]
  rw [hQ]
  let z:=(rowEquiv (R:=R) l b c hbc n m).symm v
  have hu:=Nat.card_congr (rowFiberChartEquiv r α l b c hbc (n+1) (m+1) Q₀
    (StationaryTwoWalkSource.rowEquiv e f (.inl z)))
  have hl:=Nat.card_congr (rowFiberChartEquiv r α l b c hbc n m P z)
  have hf:=StationaryTwoWalkSource.oldRowFiber_card (retainedDegree r l b c)
    (retainedAttachment α l b c) e f side π P hP z
  simpa only [z,oldRowMap,rawInsert,Equiv.symm_apply_apply,Equiv.apply_symm_apply] using hu.symm.trans (hf.trans hl)

omit [Fintype R] [Fintype I] in
theorem inserted_fresh_rowFiber_card (j : Fin 2) :
    Nat.card {w : Row R I up // (rowSetoid r α up Q).r w (freshRow (R:=R) l b c hbc e f j)}=2:=by
  have hQ : Q=rawPairingEquiv r l b c hbc (n+1) (m+1) Q₀:=by
    unfold rawInsert
    rw [Equiv.symm_apply_apply]
  rw [hQ]
  have hu:=Nat.card_congr (rowFiberChartEquiv r α l b c hbc (n+1) (m+1) Q₀
    (StationaryTwoWalkSource.rowEquiv e f (.inr j)))
  have hf:=StationaryTwoWalkSource.freshRowFiber_card (retainedDegree r l b c)
    (retainedAttachment α l b c) e f side π P hP j
  simpa only [freshRow,rawInsert,Equiv.symm_apply_apply] using hu.symm.trans hf

omit [Fintype R] [Fintype I] in
theorem clean_noReturn_old_iff (v : Row R I low) :
    RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (degree r up)=>factorRow α up z.1)
      (Q).val (oldRowMap (R:=R) l b c hbc e f v)↔
      RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (degree r low)=>factorRow α low z.1)
        (P₀).val v:=by
  let z:=(rowEquiv (R:=R) l b c hbc n m).symm v
  have hu:=noReturnAt_chart r α l b c hbc (n+1) (m+1) Q₀
    (StationaryTwoWalkSource.rowEquiv e f (.inl z))
  have hg:=(StationaryTwoWalkSource.clean_noReturn_old_iff_and_fresh (retainedDegree r l b c)
    (retainedAttachment α l b c) e f side π P hP).1 z
  have hl:=noReturnAt_chart r α l b c hbc n m P z
  simpa only [z,oldRowMap,rawInsert,Equiv.symm_apply_apply,Equiv.apply_symm_apply] using hu.trans (hg.trans hl.symm)

omit [Fintype R] [Fintype I] in
theorem clean_noReturn_fresh (j : Fin 2) :
    RowSlotSubstitution.NoReturnAt (fun z : GlobalSlots (degree r up)=>factorRow α up z.1)
      (Q).val (freshRow (R:=R) l b c hbc e f j):=by
  have h:= (noReturnAt_chart r α l b c hbc (n+1) (m+1) Q₀
    (StationaryTwoWalkSource.rowEquiv e f (.inr j))).mpr
      ((StationaryTwoWalkSource.clean_noReturn_old_iff_and_fresh (retainedDegree r l b c)
        (retainedAttachment α l b c) e f side π P hP).2 j)
  simpa only [freshRow,rawInsert,Equiv.symm_apply_apply] using h
end Inserted
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end

/-! ## `walk_clean_row_domain` -/

section

/-! The exact physical-row state predicate is transported by the actual
full source chart and genuine clean-cell row quotient. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.TwoWalk
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths)
variable {F R I : Type} [Fintype R] [Fintype I] {n k : ℕ}

omit [Fintype R] [Fintype I] in
private theorem noSingletonRows_chart_iff (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (b c : I) (hbc : b≠c) (n k : ℕ)
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree r l b c) n k) :
    NoSingletonRows r α (setLengths l b c n k) (rawPairingEquiv r l b c hbc n k P)↔
      ∀v : StationaryTwoWalkSource.PhysicalRow (RetainedRow (R:=R) l b c) n k,∃w,w≠v ∧
        (StationaryTwoWalkSource.rowSetoid (retainedDegree r l b c)
          (retainedAttachment α l b c) n k P).r w v := by
  let E:=rowEquiv (R:=R) l b c hbc n k
  constructor
  · intro h v
    obtain ⟨w,hw,hr⟩:=h (E v)
    refine ⟨E.symm w,?_,?_⟩
    · intro he
      apply hw
      have hh:=congrArg E he
      simpa only [Equiv.apply_symm_apply] using hh
    · apply (rowSetoid_chart_iff r α l b c hbc n k P _ _).mpr
      simpa only [E,Equiv.apply_symm_apply] using hr
  · intro h v
    obtain ⟨w,hw,hr⟩:=h (E.symm v)
    refine ⟨E w,?_,?_⟩
    · intro he
      apply hw
      have hh:=congrArg E.symm he
      simpa only [Equiv.symm_apply_apply] using hh
    · have hh:=(rowSetoid_chart_iff r α l b c hbc n k P _ _).mp hr
      simpa only [E,Equiv.apply_symm_apply] using hh

omit [Fintype R] [Fintype I] in
theorem clean_noSingletonRows_iff (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (b c : I) (hbc : b≠c) (e : Fin n) (f : Fin k)
    (side : Fin 2→ Fin 2) (π : Equiv.Perm (Fin 2))
    (P : StationaryTwoWalkSource.RawPairing (retainedDegree r l b c) n k)
    (hP : StationaryTwoWalkSource.CrossMates (retainedDegree r l b c) e f side P) :
    NoSingletonRows r α (setLengths l b c (n+1) (k+1))
      (rawInsert r l b c hbc
        (StationaryTwoWalkSource.endpointIndex e (side 0))
        (StationaryTwoWalkSource.endpointIndex f (side 1)) side π
        (rawPairingEquiv r l b c hbc n k P))↔
      NoSingletonRows r α (setLengths l b c n k) (rawPairingEquiv r l b c hbc n k P) := by
  have hQ : rawInsert r l b c hbc
      (StationaryTwoWalkSource.endpointIndex e (side 0))
      (StationaryTwoWalkSource.endpointIndex f (side 1)) side π
      (rawPairingEquiv r l b c hbc n k P)=
      rawPairingEquiv r l b c hbc (n+1) (k+1)
        (StationaryTwoWalkSource.rawInsert (retainedDegree r l b c)
          (StationaryTwoWalkSource.endpointIndex e (side 0))
          (StationaryTwoWalkSource.endpointIndex f (side 1)) side π P):=by
    unfold rawInsert
    rw [Equiv.symm_apply_apply]
  rw [hQ,noSingletonRows_chart_iff,noSingletonRows_chart_iff]
  exact StationaryTwoWalkSource.noSingletonPhysicalRows_iff
    (retainedDegree r l b c) (retainedAttachment α l b c) e f side π P hP
end EllipsoidFitting.Graph.MultiWalkSource.TwoWalk

end
