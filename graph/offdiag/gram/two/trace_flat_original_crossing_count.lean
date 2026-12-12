import graph.multi.walk.two.walk_clean_pendant_mate
import graph.multi.walk.open.raw_index_naturality
import graph.offdiag.gram.two.trace_terminal_proper_numeric

/-!
# Trace flat original crossing count

This module collects the following parts, each in its own section:

- `trace_clean_crossing_count`: INERT75, UNCOMPILED. Actual fresh-eight A addition on two selected walks, with arbitrary retained source colors/copy addresses. This is a literal slot count; no generated quotient/card/count oracle is
- `trace_flat_original_crossing_count`
-/

/-! ## `trace_clean_crossing_count` -/

section

/-! INERT75, UNCOMPILED. Actual fresh-eight A addition on two selected
walks, with arbitrary retained source colors/copy addresses. This is a
literal slot count; no generated quotient/card/count oracle is assumed. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk
variable {F : Type} [Fintype F] {n k : ℕ}

/-- The original copy address, including every retained source factor. -/
def twoTraceSlotCopy (sourceCopy : F  →  Fin 2) (l : Fin 2  →  ℕ)
    (z : GlobalSlots (degree (fun _ : F => 1) l)) : Fin 2 :=
  match z.1 with
  | .inl f => sourceCopy f
  | .inr f => f.1

def twoTraceCrossingCount (sourceCopy : F  →  Fin 2) (l : Fin 2  →  ℕ)
    (P : RawPairing (fun _ : F => 1) l) : ℕ :=
  ∑ z,if twoTraceSlotCopy sourceCopy l z=0 ∧
    twoTraceSlotCopy sourceCopy l (P.val z)=1 then 1 else 0

omit [Fintype F] in
private theorem twoTraceSlotCopy_gram (sourceCopy : F  →  Fin 2)
    (l : Fin 2  →  ℕ) (a : Edge l) (u t : Fin 2) :
    twoTraceSlotCopy sourceCopy l (gramSlot (fun _ : F => 1) l a u t)=a.1 := rfl

omit [Fintype F] in
private theorem distinctOld_copy (sourceCopy : F  →  Fin 2) (l : Fin 2  →  ℕ)
    (b c : Fin 2) (hbc : b ≠ c) (p : Fin (n+1)) (q : Fin (k+1))
    (z : GlobalSlots (degree (fun _ : F => 1) (setLengths l b c n k))) :
    twoTraceSlotCopy sourceCopy (setLengths l b c (n+1) (k+1))
      (TwoWalk.oldSlots (fun _ : F => 1) l b c hbc p q z)=
      twoTraceSlotCopy sourceCopy (setLengths l b c n k) z := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f =>
    change Fin 1 at v
    change twoTraceSlotCopy sourceCopy (setLengths l b c (n+1) (k+1))
      (TwoWalk.oldSlots (fun _ : F => 1) l b c hbc p q ⟨.inl f,v⟩)=sourceCopy f
    exact congrArg (twoTraceSlotCopy sourceCopy (setLengths l b c (n+1) (k+1)))
      (TwoWalk.oldSlots_source (fun _ : F => 1) l b c hbc p q f v)
  | inr f =>
    rcases f with ⟨a,e,w⟩
    change Fin 1 at v
    have hv : v=(0 : Fin 1) := Subsingleton.elim _ _
    subst v
    fin_cases w
    · change twoTraceSlotCopy _ _ (TwoWalk.oldSlots _ _ _ _ _ _ _
        (gramSlot _ _ ⟨a,e⟩ 0 0))=a
      rw [TwoWalk.oldSlots_gramSlot,twoTraceSlotCopy_gram];rfl
    · change twoTraceSlotCopy _ _ (TwoWalk.oldSlots _ _ _ _ _ _ _
        (gramSlot _ _ ⟨a,e⟩ 1 0))=a
      rw [TwoWalk.oldSlots_gramSlot,twoTraceSlotCopy_gram];rfl
    · change twoTraceSlotCopy _ _ (TwoWalk.oldSlots _ _ _ _ _ _ _
        (gramSlot _ _ ⟨a,e⟩ 0 1))=a
      rw [TwoWalk.oldSlots_gramSlot,twoTraceSlotCopy_gram];rfl
    · change twoTraceSlotCopy _ _ (TwoWalk.oldSlots _ _ _ _ _ _ _
        (gramSlot _ _ ⟨a,e⟩ 1 1))=a
      rw [TwoWalk.oldSlots_gramSlot,twoTraceSlotCopy_gram];rfl

omit [Fintype F] in
private theorem distinctNew_copy (sourceCopy : F  →  Fin 2) (l : Fin 2  →  ℕ)
    (b c : Fin 2) (hbc : b ≠ c) (p : Fin (n+1)) (q : Fin (k+1))
    (side : Fin 2  →  Fin 2) (j t u : Fin 2) :
    twoTraceSlotCopy sourceCopy (setLengths l b c (n+1) (k+1))
      (TwoWalk.cleanNewSlots (fun _ : F => 1) l b c hbc p q
        (gramCorePathNewSlotEquiv side ((j,t),u)))=(if j=0 then b else c) := by
  rw [TwoWalk.cleanNewSlots_state,twoTraceSlotCopy_gram]
  fin_cases j
  · change (cleanFreshEdge l b c hbc p q (0 : Fin 2)).fst=b
    rw [cleanFreshEdge_zero]
  · change (cleanFreshEdge l b c hbc p q (1 : Fin 2)).fst=c
    rw [cleanFreshEdge_one]

/-- One actual DISTINCT clean unit adds FOUR original left crossing
slots, one for each slot in its fresh copy-0 edge. This is independent
of both actual endpoint sides and the true coordinate permutation. -/
theorem twoTraceCrossingCount_distinct (sourceCopy : F  →  Fin 2)
    (l : Fin 2  →  ℕ) (b c : Fin 2) (hbc : b ≠ c)
    (p : Fin (n+1)) (q : Fin (k+1)) (side : Fin 2  →  Fin 2)
    (π : Equiv.Perm (Fin 2))
    (P : RawPairing (fun _ : F => 1) (setLengths l b c n k)) :
    twoTraceCrossingCount sourceCopy (setLengths l b c (n+1) (k+1))
      (TwoWalk.rawInsert (fun _ : F => 1) l b c hbc p q side π P)=
      twoTraceCrossingCount sourceCopy (setLengths l b c n k) P+4 := by
  let E:=TwoWalk.cleanSlotPartitionEquiv (fun _ : F => 1) l b c hbc p q
  let Q:=TwoWalk.rawInsert (fun _ : F => 1) l b c hbc p q side π P
  let f:=fun z : GlobalSlots (degree (fun _ : F => 1)
      (setLengths l b c (n+1) (k+1))) =>
    if twoTraceSlotCopy sourceCopy _ z=0 ∧
      twoTraceSlotCopy sourceCopy _ (Q.val z)=1 then (1 : ℕ) else 0
  change (∑ z,f z)=_
  rw [←E.sum_comp f,Fintype.sum_sum_type]
  have hold : (∑ z,f (E (.inl z)))=
      twoTraceCrossingCount sourceCopy (setLengths l b c n k) P := by
    apply Finset.sum_congr rfl
    intro z _
    dsimp only [f,E,Q]
    rw [TwoWalk.cleanSlotPartitionEquiv_old,TwoWalk.oldSlots_mate,
      distinctOld_copy,distinctOld_copy]
  rw [hold]
  apply congrArg (fun x => twoTraceCrossingCount sourceCopy (setLengths l b c n k) P+x)
  rw [←(gramCorePathNewSlotEquiv side).sum_comp
    (fun w => f (E (.inr w)))]
  have hnew (j t u : Fin 2) : f (E (.inr (gramCorePathNewSlotEquiv side ((j,t),u))))=
      (if (if j=0 then b else c)=0 ∧
        (if j=0 then c else b)=1 then (1 : ℕ) else 0) := by
    dsimp only [f,E,Q]
    rw [TwoWalk.cleanSlotPartitionEquiv_new,TwoWalk.cleanNewSlots_mate,
      gramCorePathNewRawPairing_apply,distinctNew_copy]
    fin_cases j
    · simp only [gramCorePathNewMate]
      rw [distinctNew_copy]
      rfl
    · simp only [gramCorePathNewMate]
      rw [distinctNew_copy]
      rfl
  simp_rw [Fintype.sum_prod_type,hnew]
  fin_cases b <;> fin_cases c
  · exact (hbc rfl).elim
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]
  · exact (hbc rfl).elim


section SameCopy
open CompressedLiftGram.SchurSourcePhysical.Stationary

omit [Fintype F] in
private theorem openOld_source (r : F  →  ℕ) (l : Fin 2  →  ℕ) (b : Fin 2)
    (L : FiniteOpenDoubleGap.Layout n) (f : F) (v : Fin (r f)) :
    OpenClean.oldSlots r l b L ⟨.inl f,v⟩=⟨.inl f,v⟩ := by
  have hz : OpenClean.slotEquiv r l b n
      (⟨.inl (.inl f),v⟩ : GlobalSlots (StationaryGramSource.degree
        (OpenClean.retainedDegree r l b) n))=
      (⟨.inl f,v⟩ : GlobalSlots (degree r (setLength l b n))) := rfl
  have hs:=StationaryGramSource.OpenClean.cleanSlotEquiv_source
    (OpenClean.retainedDegree r l b) L (.inl f) v
  exact (congrArg (OpenClean.oldSlots r l b L) hz).symm.trans
    ((OpenClean.oldSlots_chart r l b L ⟨.inl (.inl f),v⟩).trans
      ((congrArg (OpenClean.slotEquiv r l b (n+2)) hs).trans rfl))

omit [Fintype F] in
private theorem openOld_copy (sourceCopy : F  →  Fin 2) (l : Fin 2  →  ℕ)
    (b : Fin 2) (L : FiniteOpenDoubleGap.Layout n)
    (z : GlobalSlots (degree (fun _ : F => 1) (setLength l b n))) :
    twoTraceSlotCopy sourceCopy (setLength l b (n+2))
      (OpenClean.oldSlots (fun _ : F => 1) l b L z)=
      twoTraceSlotCopy sourceCopy (setLength l b n) z := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f =>
    change Fin 1 at v
    change twoTraceSlotCopy sourceCopy (setLength l b (n+2))
      (OpenClean.oldSlots (fun _ : F => 1) l b L ⟨.inl f,v⟩)=sourceCopy f
    exact congrArg (twoTraceSlotCopy sourceCopy (setLength l b (n+2)))
      (openOld_source (fun _ : F => 1) l b L f v)
  | inr f =>
    rcases f with ⟨a,e,w⟩
    change Fin 1 at v
    have hv : v=(0 : Fin 1) := Subsingleton.elim _ _
    subst v
    fin_cases w
    · change twoTraceSlotCopy _ _ (OpenClean.oldSlots _ _ _ _
        (gramSlot _ _ ⟨a,e⟩ 0 0))=a
      rw [OpenClean.oldSlots_gramSlot,twoTraceSlotCopy_gram];rfl
    · change twoTraceSlotCopy _ _ (OpenClean.oldSlots _ _ _ _
        (gramSlot _ _ ⟨a,e⟩ 1 0))=a
      rw [OpenClean.oldSlots_gramSlot,twoTraceSlotCopy_gram];rfl
    · change twoTraceSlotCopy _ _ (OpenClean.oldSlots _ _ _ _
        (gramSlot _ _ ⟨a,e⟩ 0 1))=a
      rw [OpenClean.oldSlots_gramSlot,twoTraceSlotCopy_gram];rfl
    · change twoTraceSlotCopy _ _ (OpenClean.oldSlots _ _ _ _
        (gramSlot _ _ ⟨a,e⟩ 1 1))=a
      rw [OpenClean.oldSlots_gramSlot,twoTraceSlotCopy_gram];rfl

omit [Fintype F] in
private theorem openNew_copy (sourceCopy : F  →  Fin 2) (l : Fin 2  →  ℕ)
    (b : Fin 2) (L : FiniteOpenDoubleGap.Layout n) (w : GramWickSlot 2) :
    twoTraceSlotCopy sourceCopy (setLength l b (n+2))
      (OpenClean.cleanNewSlots (fun _ : F => 1) l b L w)=b := by
  obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩:=(gramCorePathNewSlotEquiv (fun _ => 0)).surjective w
  rw [OpenClean.cleanNewSlots_state,twoTraceSlotCopy_gram]
  rfl

private noncomputable def openSlotPartition (l : Fin 2  →  ℕ) (b : Fin 2)
    (L : FiniteOpenDoubleGap.Layout n) :
    GlobalSlots (degree (fun _ : F => 1) (setLength l b n))⊕GramWickSlot 2≃
      GlobalSlots (degree (fun _ : F => 1) (setLength l b (n+2))) :=
  (Equiv.sumCongr (OpenClean.slotEquiv (fun _ : F => 1) l b n).symm
    (Equiv.refl _)).trans
      ((StationaryGramSource.OpenClean.cleanSlotEquiv
        (OpenClean.retainedDegree (fun _ : F => 1) l b) L).trans
          (OpenClean.slotEquiv (fun _ : F => 1) l b (n+2)))

omit [Fintype F] in
private theorem openNew_mate (r : F  →  ℕ) (l : Fin 2  →  ℕ) (b : Fin 2)
    (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2  →  Fin 2)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r (setLength l b n))
    (w : GramWickSlot 2) :
    (OpenClean.rawInsert r l b L side π P).val (OpenClean.cleanNewSlots r l b L w)=
      OpenClean.cleanNewSlots r l b L ((gramCorePathNewRawPairing side π).val w) := by
  change (OpenClean.rawPairingEquiv r l b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert (OpenClean.retainedDegree r l b) L side π
      ((OpenClean.rawPairingEquiv r l b n).symm P))).val
        (OpenClean.slotEquiv r l b (n+2)
          (StationaryGramSource.OpenClean.cleanSlotEquiv (OpenClean.retainedDegree r l b) L (.inr w)))=_
  rw [OpenClean.rawPairingEquiv_mate,StationaryGramSource.OpenClean.cleanRawInsert_new]
  rfl

/-- A genuine same-copy OPEN clean unit introduces no cross-copy mate.
All old original cross mates remain, including retained H1 sources. -/
theorem twoTraceCrossingCount_open (sourceCopy : F  →  Fin 2) (l : Fin 2  →  ℕ)
    (b : Fin 2) (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2  →  Fin 2)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing (fun _ : F => 1) (setLength l b n)) :
    twoTraceCrossingCount sourceCopy (setLength l b (n+2))
      (OpenClean.rawInsert (fun _ : F => 1) l b L side π P)=
      twoTraceCrossingCount sourceCopy (setLength l b n) P := by
  let E:=openSlotPartition (F:=F) l b L
  let Q:=OpenClean.rawInsert (fun _ : F => 1) l b L side π P
  let f:=fun z : GlobalSlots (degree (fun _ : F => 1) (setLength l b (n+2))) =>
    if twoTraceSlotCopy sourceCopy _ z=0 ∧
      twoTraceSlotCopy sourceCopy _ (Q.val z)=1 then (1 : ℕ) else 0
  change (∑ z,f z)=_
  rw [←E.sum_comp f,Fintype.sum_sum_type]
  have hold : (∑ z,f (E (.inl z)))=
      twoTraceCrossingCount sourceCopy (setLength l b n) P := by
    apply Finset.sum_congr rfl
    intro z _
    change (if twoTraceSlotCopy _ _ (OpenClean.oldSlots _ _ _ _ z)=0 ∧
      twoTraceSlotCopy _ _ (Q.val (OpenClean.oldSlots _ _ _ _ z))=1 then 1 else 0)=_
    dsimp only [Q]
    rw [OpenClean.oldSlots_mate,openOld_copy,openOld_copy]
  rw [hold]
  have hnew : (∑ w,f (E (.inr w)))=0 := by
    apply Finset.sum_eq_zero
    intro w _
    change (if twoTraceSlotCopy _ _ (OpenClean.cleanNewSlots _ _ _ _ w)=0 ∧
      twoTraceSlotCopy _ _ (Q.val (OpenClean.cleanNewSlots _ _ _ _ w))=1 then 1 else 0)=0
    dsimp only [Q]
    rw [openNew_mate,openNew_copy,openNew_copy]
    fin_cases b <;> simp
  rw [hnew,Nat.add_zero]

end SameCopy

end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `trace_flat_original_crossing_count` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath
open InitialWrapHermite

private theorem crossing77_bool_eq_of_iff {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ q) : (if p then (1 : ℕ) else 0)=(if q then 1 else 0) := by
  by_cases hp : p
  · have hq := h.mp hp
    rw [ite_eq_left hp,ite_eq_left hq]
  · have hq : ¬q := fun hq => hp (h.mpr hq)
    rw [ite_eq_right hp,ite_eq_right hq]

/-- Original copy flags are preserved on EVERY physical source/path slot. -/
theorem originalSlots_copy (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) (z : NativeSlots l) :
    copy (originalSlots l e0 z)=MultiWalkSource.twoTraceSlotCopy (fun f : SourceFactor => f.1) l z := by
  have hc (w : ActualSlots l) : copy (sumSlotChart l w)=w.1.1 := by
    rcases w with ⟨⟨b,f⟩,v⟩
    fin_cases b <;> rfl
  change copy (sumSlotChart l (slotChart l e0 z))=_
  rw [hc,slotChart_factor,factorChart_copy]
  rcases z with ⟨f,v⟩
  cases f <;> rfl

private theorem leftCrossingCount_eq_fullSlotSum {k ell : ℕ} (P : Raw k ell) :
    leftCrossingCount P=
      ∑z : Slots k ell,if copy z=0 ∧ copy (P.val z)=1 then (1 : ℕ) else 0 := by
  rw [Fintype.sum_sum_type]
  have hl : (∑z : GramWickSlot k,if copy ((.inl z) : Slots k ell)=0 ∧ copy (P.val (.inl z))=1 then (1 : ℕ) else 0)=
      leftCrossingCount P := by
    calc
      _ = ∑z : GramWickSlot k,if copy (P.val (.inl z))=1 then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        apply crossing77_bool_eq_of_iff
        change ((0 : Fin 2)=0 ∧ copy (P.val (.inl z))=1) ↔ copy (P.val (.inl z))=1
        constructor
        · exact And.right
        · intro h
          exact ⟨rfl,h⟩
      _ = _ := by
        simpa only [leftCrossingCount,leftCrossingSlots,Nat.cast_id] using
          Finset.sum_boole (R:=ℕ) (fun z : GramWickSlot k => copy (P.val (.inl z))=1) Finset.univ
  have hr : (∑z : GramWickSlot ell,if copy ((.inr z) : Slots k ell)=0 ∧ copy (P.val (.inr z))=1 then (1 : ℕ) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro z _
    apply ite_eq_right
    intro h
    have hh : (1 : Fin 2)=0 := h.1
    exact (by decide : (1 : Fin 2) ≠ 0) hh
  rw [hl,hr,Nat.add_zero]

/-- The exact native original-copy counter equals the ORIGINAL two-word
left-crossing multiplicity, including retained H1 source slots. -/
theorem actualA_rawSumChart (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1)) (P : NativeRaw l) :
    leftCrossingCount (rawSumChart l e0 P)=
      MultiWalkSource.twoTraceCrossingCount (fun f : SourceFactor => f.1) l P := by
  rw [leftCrossingCount_eq_fullSlotSum]
  rw [←(originalSlots l e0).sum_comp (fun z : Slots (l 0+1) (l 1+1) =>
    if copy z=0 ∧ copy ((rawSumChart l e0 P).val z)=1 then (1 : ℕ) else 0)]
  unfold MultiWalkSource.twoTraceCrossingCount
  apply Finset.sum_congr rfl
  intro z _
  rw [originalSlots_mate,originalSlots_copy,originalSlots_copy]
  exact crossing77_bool_eq_of_iff Iff.rfl

/-- A literal held protected mate supplies strictly positive ORIGINAL A,
with the original two source colors and their exact chosen edge addresses. -/
theorem actualA_pos_of_held_source_mate (l : Fin 2  →  ℕ) (e0 : ∀b,Fin (l b+1))
    (P : NativeRaw l) (u v : Fin 4)
    (h : P.val (⟨.inl ((0 : Fin 2),u),⟨0,by change 0<1;omega⟩⟩ : NativeSlots l)=⟨.inl ((1 : Fin 2),v),⟨0,by change 0<1;omega⟩⟩) :
    0 < leftCrossingCount (rawSumChart l e0 P) := by
  rw [actualA_rawSumChart]
  let z : NativeSlots l := ⟨.inl ((0 : Fin 2),u),⟨0,by change 0<1;omega⟩⟩
  have ht : 1  ≤  MultiWalkSource.twoTraceCrossingCount (fun f : SourceFactor => f.1) l P := by
    have hh := Finset.single_le_sum (f:=fun w : NativeSlots l =>
      if MultiWalkSource.twoTraceSlotCopy (fun f : SourceFactor => f.1) l w=0 ∧
        MultiWalkSource.twoTraceSlotCopy (fun f : SourceFactor => f.1) l (P.val w)=1 then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
    change (if MultiWalkSource.twoTraceSlotCopy (fun f : SourceFactor => f.1) l z=0 ∧
      MultiWalkSource.twoTraceSlotCopy (fun f : SourceFactor => f.1) l (P.val z)=1 then 1 else 0)  ≤  _ at hh
    have hm : P.val z=⟨.inl ((1 : Fin 2),v),⟨0,by change 0<1;omega⟩⟩ := h
    have hc : MultiWalkSource.twoTraceSlotCopy (fun f : SourceFactor => f.1) l z=0 ∧
        MultiWalkSource.twoTraceSlotCopy (fun f : SourceFactor => f.1) l (P.val z)=1 := by
      constructor
      · rfl
      · rw [hm]
        rfl
    rw [ite_eq_left hc] at hh
    change 1 ≤ ∑w : NativeSlots l,
      if MultiWalkSource.twoTraceSlotCopy (fun f : SourceFactor => f.1) l w=0 ∧
        MultiWalkSource.twoTraceSlotCopy (fun f : SourceFactor => f.1) l (P.val w)=1
        then (1 : ℕ) else 0
    exact hh
  omega
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading.FlatTwoPath

end
