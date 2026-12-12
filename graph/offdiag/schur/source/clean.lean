import graph.offdiag.schur.source.energy_component_adapter
import graph.offdiag.schur.source.clean_numeric_state
import graph.multi.walk.two.walk_clean_pendant_mate
import graph.multi.walk.open.raw_index_naturality
import graph.multi.walk.clean.distinct_raw_reassembly
import graph.multi.walk.clean.full_signed_family
import graph.offdiag.schur.actual.reduced_domain
import graph.finite.strip

/-!
# Clean

This module collects the following parts, each in its own section:

- `clean_block_support`
- `clean_numeric_stream`
-/

/-! ## `clean_block_support` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource.BlockSupport
open InitialWrapHermite CompressedLiftGram
open CompressedLiftGram.SchurSourcePhysical.TwoWalk
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength)
variable {F I K : Type} [Fintype I] [Fintype K]

/-- The original source factor and original walk keep their true block. -/
def slotBlock (r : F  →  ℕ) (φ : F  →  K) (κ : I  →  K) (l : I  →  ℕ)
    (z : GlobalSlots (degree r l)) : K :=
  match z.1 with
  | .inl f => φ f
  | .inr f => κ f.1

omit [Fintype I] [Fintype K] in
@[simp] theorem slotBlock_gram (r : F  →  ℕ) (φ : F  →  K) (κ : I  →  K)
    (l : I  →  ℕ) (a : Edge l) (u t : Fin 2) :
    slotBlock r φ κ l (gramSlot r l a u t)=κ a.1 := rfl

omit [Fintype I] [Fintype K] in
/-- One genuine old clean mate already joins the two endpoint blocks. -/
private theorem isolated_cleanPartner_membership (r : F  →  ℕ) (φ : F  →  K) (κ : I  →  K)
    (l : I  →  ℕ) (P : RawPairing r l) {a b : Edge l}
    (hp : CleanPartner r l P a b) (k : K)
    (hi : Wick.CopyIsolated (slotBlock r φ κ l) P k) :
    κ a.1=k  ↔  κ b.1=k := by
  have go {a b : Edge l} (hp : CleanPartner r l P a b) (ha : κ a.1=k) : κ b.1=k := by
    obtain ⟨hne,π,η,hm⟩ := hp
    have h := hi (gramSlot r l a 0 0) (by simpa only [slotBlock_gram] using ha)
    rw [hm 0 0,slotBlock_gram] at h
    exact h
  exact ⟨go hp,go (CleanPartner.symm r l P hp)⟩

omit [Fintype I] in
theorem isolatedCopies_lengthCast (r : F  →  ℕ) (φ : F  →  K) (κ : I  →  K)
    {l k : I  →  ℕ} (h : l=k) (P : RawPairing r l) :
    Wick.isolatedCopies (slotBlock r φ κ k) (rawLengthCast r h P)=
      Wick.isolatedCopies (slotBlock r φ κ l) P := by
  cases h
  rfl

section Distinct
variable {n m : ℕ}

omit [Fintype K] in
omit [Fintype I] in
private theorem distinctOld_block (r : F  →  ℕ) (φ : F  →  K) (κ : I  →  K)
    (l : I  →  ℕ) (b c : I) (hbc : b  ≠  c) (p : Fin (n+1)) (q : Fin (m+1))
    (z : GlobalSlots (degree r (setLengths l b c n m))) :
    slotBlock r φ κ (setLengths l b c (n+1) (m+1))
      (TwoWalk.oldSlots r l b c hbc p q z)=slotBlock r φ κ (setLengths l b c n m) z := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f =>
    change Fin (r f) at v
    change slotBlock r φ κ _ (TwoWalk.oldSlots r l b c hbc p q ⟨.inl f,v⟩)=φ f
    rw [TwoWalk.oldSlots_source]
    rfl
  | inr f =>
    rcases f with ⟨a,e,w⟩
    change Fin 1 at v
    have hv : v=(0 : Fin 1) := Subsingleton.elim _ _
    subst v
    fin_cases w
    · change slotBlock r φ κ _ (TwoWalk.oldSlots r l b c hbc p q
        (gramSlot r _ ⟨a,e⟩ 0 0))=κ a
      rw [TwoWalk.oldSlots_gramSlot,slotBlock_gram]
      rfl
    · change slotBlock r φ κ _ (TwoWalk.oldSlots r l b c hbc p q
        (gramSlot r _ ⟨a,e⟩ 1 0))=κ a
      rw [TwoWalk.oldSlots_gramSlot,slotBlock_gram]
      rfl
    · change slotBlock r φ κ _ (TwoWalk.oldSlots r l b c hbc p q
        (gramSlot r _ ⟨a,e⟩ 0 1))=κ a
      rw [TwoWalk.oldSlots_gramSlot,slotBlock_gram]
      rfl
    · change slotBlock r φ κ _ (TwoWalk.oldSlots r l b c hbc p q
        (gramSlot r _ ⟨a,e⟩ 1 1))=κ a
      rw [TwoWalk.oldSlots_gramSlot,slotBlock_gram]
      rfl

omit [Fintype K] in
omit [Fintype I] in
private theorem distinctNew_block (r : F  →  ℕ) (φ : F  →  K) (κ : I  →  K)
    (l : I  →  ℕ) (b c : I) (hbc : b  ≠  c) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2  →  Fin 2) (j t u : Fin 2) :
    slotBlock r φ κ (setLengths l b c (n+1) (m+1))
      (TwoWalk.cleanNewSlots r l b c hbc p q
        (gramCorePathNewSlotEquiv side ((j,t),u)))=(if j=0 then κ b else κ c) := by
  rw [TwoWalk.cleanNewSlots_state,slotBlock_gram]
  fin_cases j
  · change κ (cleanFreshEdge l b c hbc p q (0 : Fin 2)).fst=κ b
    rw [cleanFreshEdge_zero]
  · change κ (cleanFreshEdge l b c hbc p q (1 : Fin 2)).fst=κ c
    rw [cleanFreshEdge_one]

omit [Fintype I] in
/-- The lower anchor is a real CleanPartner, so the fresh eight slots
cannot create the first cross-BLOCK mate for any block. -/
theorem distinct_isolatedCopies (r : F  →  ℕ) (φ : F  →  K) (κ : I  →  K)
    (l : I  →  ℕ) (b c : I) (hbc : b  ≠  c) (p : Fin (n+1)) (q : Fin (m+1))
    (side : Fin 2  →  Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing r (setLengths l b c n m))
    (a a' : Edge (setLengths l b c n m))
    (ha : a.1=b) (ha' : a'.1=c) (hp : CleanPartner r _ P a a') :
    Wick.isolatedCopies (slotBlock r φ κ (setLengths l b c (n+1) (m+1)))
      (TwoWalk.rawInsert r l b c hbc p q side π P)=
        Wick.isolatedCopies (slotBlock r φ κ (setLengths l b c n m)) P := by
  let E := TwoWalk.cleanSlotPartitionEquiv r l b c hbc p q
  let Q := TwoWalk.rawInsert r l b c hbc p q side π P
  have hi (k : K) : Wick.CopyIsolated (slotBlock r φ κ _) Q k  ↔ 
      Wick.CopyIsolated (slotBlock r φ κ _) P k := by
    constructor
    · intro h z hz
      have hh := h (E (.inl z)) (by
        change slotBlock r φ κ _ (TwoWalk.oldSlots r l b c hbc p q z)=k
        rw [distinctOld_block]
        exact hz)
      change slotBlock r φ κ _ (Q.val (TwoWalk.oldSlots r l b c hbc p q z))=k at hh
      rw [TwoWalk.oldSlots_mate,distinctOld_block] at hh
      exact hh
    · intro h z hz
      have hc : κ b=k  ↔  κ c=k := by
        simpa only [ha,ha'] using isolated_cleanPartner_membership r φ κ _ P hp k h
      obtain ⟨w,rfl⟩ := E.surjective z
      cases w with
      | inl w =>
        change slotBlock r φ κ _ (Q.val (TwoWalk.oldSlots r l b c hbc p q w))=k
        rw [TwoWalk.oldSlots_mate,distinctOld_block]
        apply h w
        change slotBlock r φ κ _ (TwoWalk.oldSlots r l b c hbc p q w)=k at hz
        rwa [distinctOld_block] at hz
      | inr w =>
        obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩ := (gramCorePathNewSlotEquiv side).surjective w
        change slotBlock r φ κ _ (Q.val (TwoWalk.cleanNewSlots r l b c hbc p q
          (gramCorePathNewSlotEquiv side ((j,t),u))))=k
        change slotBlock r φ κ _ (TwoWalk.cleanNewSlots r l b c hbc p q
          (gramCorePathNewSlotEquiv side ((j,t),u)))=k at hz
        rw [distinctNew_block] at hz
        rw [TwoWalk.cleanNewSlots_mate,gramCorePathNewRawPairing_apply]
        fin_cases j
        · simp only [gramCorePathNewMate] at *
          rw [distinctNew_block]
          exact hc.mp hz
        · simp only [gramCorePathNewMate] at *
          rw [distinctNew_block]
          exact hc.mpr hz
  ext k
  simp only [Wick.isolatedCopies,Finset.mem_filter,Finset.mem_univ,true_and]
  exact hi k
end Distinct

section Open
variable {n : ℕ}

omit [Fintype I] in
private theorem openOld_source (r : F  →  ℕ) (l : I  →  ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (f : F) (v : Fin (r f)) :
    OpenClean.oldSlots r l b L ⟨.inl f,v⟩=⟨.inl f,v⟩ := by
  have hz : OpenClean.slotEquiv r l b n
      (⟨.inl (.inl f),v⟩ : GlobalSlots (StationaryGramSource.degree
        (OpenClean.retainedDegree r l b) n))=(⟨.inl f,v⟩ : GlobalSlots (degree r (setLength l b n))) := rfl
  have hs := StationaryGramSource.OpenClean.cleanSlotEquiv_source
    (OpenClean.retainedDegree r l b) L (.inl f) v
  exact (congrArg (OpenClean.oldSlots r l b L) hz).symm.trans
    ((OpenClean.oldSlots_chart r l b L ⟨.inl (.inl f),v⟩).trans
      ((congrArg (OpenClean.slotEquiv r l b (n+2)) hs).trans rfl))

omit [Fintype K] in
omit [Fintype I] in
private theorem openOld_block (r : F  →  ℕ) (φ : F  →  K) (κ : I  →  K)
    (l : I  →  ℕ) (b : I) (L : FiniteOpenDoubleGap.Layout n)
    (z : GlobalSlots (degree r (setLength l b n))) :
    slotBlock r φ κ (setLength l b (n+2)) (OpenClean.oldSlots r l b L z)=
      slotBlock r φ κ (setLength l b n) z := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f =>
    change Fin (r f) at v
    change slotBlock r φ κ _ (OpenClean.oldSlots r l b L ⟨.inl f,v⟩)=φ f
    rw [openOld_source]
    rfl
  | inr f =>
    rcases f with ⟨a,e,w⟩
    change Fin 1 at v
    have hv : v=(0 : Fin 1) := Subsingleton.elim _ _
    subst v
    fin_cases w
    · change slotBlock r φ κ _ (OpenClean.oldSlots r l b L (gramSlot r _ ⟨a,e⟩ 0 0))=κ a
      rw [OpenClean.oldSlots_gramSlot,slotBlock_gram]
      rfl
    · change slotBlock r φ κ _ (OpenClean.oldSlots r l b L (gramSlot r _ ⟨a,e⟩ 1 0))=κ a
      rw [OpenClean.oldSlots_gramSlot,slotBlock_gram]
      rfl
    · change slotBlock r φ κ _ (OpenClean.oldSlots r l b L (gramSlot r _ ⟨a,e⟩ 0 1))=κ a
      rw [OpenClean.oldSlots_gramSlot,slotBlock_gram]
      rfl
    · change slotBlock r φ κ _ (OpenClean.oldSlots r l b L (gramSlot r _ ⟨a,e⟩ 1 1))=κ a
      rw [OpenClean.oldSlots_gramSlot,slotBlock_gram]
      rfl

omit [Fintype I] [Fintype K] in
private theorem openNew_block (r : F  →  ℕ) (φ : F  →  K) (κ : I  →  K)
    (l : I  →  ℕ) (b : I) (L : FiniteOpenDoubleGap.Layout n) (w : GramWickSlot 2) :
    slotBlock r φ κ (setLength l b (n+2)) (OpenClean.cleanNewSlots r l b L w)=κ b := by
  obtain ⟨⟨⟨j,t⟩,u⟩,rfl⟩ := (gramCorePathNewSlotEquiv (fun _=>0)).surjective w
  rw [OpenClean.cleanNewSlots_state,slotBlock_gram]
  rfl

private noncomputable def openSlotPartition (r : F  →  ℕ) (l : I  →  ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) :
    GlobalSlots (degree r (setLength l b n))⊕GramWickSlot 2 ≃
      GlobalSlots (degree r (setLength l b (n+2))) :=
  (Equiv.sumCongr (OpenClean.slotEquiv r l b n).symm (Equiv.refl _)).trans
    ((StationaryGramSource.OpenClean.cleanSlotEquiv (OpenClean.retainedDegree r l b) L).trans
      (OpenClean.slotEquiv r l b (n+2)))

omit [Fintype I] in
private theorem openNew_mate (r : F  →  ℕ) (l : I  →  ℕ) (b : I)
    (L : FiniteOpenDoubleGap.Layout n) (side : Fin 2  →  Fin 2)
    (π : Equiv.Perm (Fin 2)) (P : RawPairing r (setLength l b n)) (w : GramWickSlot 2) :
    (OpenClean.rawInsert r l b L side π P).val (OpenClean.cleanNewSlots r l b L w)=
      OpenClean.cleanNewSlots r l b L ((gramCorePathNewRawPairing side π).val w) := by
  change (OpenClean.rawPairingEquiv r l b (n+2)
    (StationaryGramSource.OpenClean.cleanRawInsert (OpenClean.retainedDegree r l b) L side π
      ((OpenClean.rawPairingEquiv r l b n).symm P))).val
      (OpenClean.slotEquiv r l b (n+2)
        (StationaryGramSource.OpenClean.cleanSlotEquiv (OpenClean.retainedDegree r l b) L (.inr w)))=_
  rw [OpenClean.rawPairingEquiv_mate,StationaryGramSource.OpenClean.cleanRawInsert_new]
  rfl

omit [Fintype I] in
/-- Both fresh edges are in ONE original copy, so they create no
cross-block mate. Every old mate and its original block are literal. -/
theorem open_isolatedCopies (r : F  →  ℕ) (φ : F  →  K) (κ : I  →  K)
    (l : I  →  ℕ) (b : I) (L : FiniteOpenDoubleGap.Layout n)
    (side : Fin 2  →  Fin 2) (π : Equiv.Perm (Fin 2))
    (P : RawPairing r (setLength l b n)) :
    Wick.isolatedCopies (slotBlock r φ κ (setLength l b (n+2)))
      (OpenClean.rawInsert r l b L side π P)=
        Wick.isolatedCopies (slotBlock r φ κ (setLength l b n)) P := by
  let E := openSlotPartition r l b L
  let Q := OpenClean.rawInsert r l b L side π P
  have hi (k : K) : Wick.CopyIsolated (slotBlock r φ κ _) Q k  ↔ 
      Wick.CopyIsolated (slotBlock r φ κ _) P k := by
    constructor
    · intro h z hz
      have hh := h (E (.inl z)) (by
        change slotBlock r φ κ _ (OpenClean.oldSlots r l b L z)=k
        rw [openOld_block]
        exact hz)
      change slotBlock r φ κ _ (Q.val (OpenClean.oldSlots r l b L z))=k at hh
      rw [OpenClean.oldSlots_mate,openOld_block] at hh
      exact hh
    · intro h z hz
      obtain ⟨w,rfl⟩ := E.surjective z
      cases w with
      | inl w =>
        change slotBlock r φ κ _ (Q.val (OpenClean.oldSlots r l b L w))=k
        rw [OpenClean.oldSlots_mate,openOld_block]
        apply h w
        change slotBlock r φ κ _ (OpenClean.oldSlots r l b L w)=k at hz
        rwa [openOld_block] at hz
      | inr w =>
        change slotBlock r φ κ _ (Q.val (OpenClean.cleanNewSlots r l b L w))=k
        rw [openNew_mate,openNew_block]
        change slotBlock r φ κ _ (OpenClean.cleanNewSlots r l b L w)=k at hz
        rwa [openNew_block] at hz
  ext k
  simp only [Wick.isolatedCopies,Finset.mem_filter,Finset.mem_univ,true_and]
  exact hi k
end Open

section State
variable {R : Type} [Fintype R] {r : F  →  ℕ} {α : F  →  Attachment R I} {N : ℕ}
open RawCleanUnitState

/-- Actual DISTINCT state extension: the existing lower anchor witness is
computed from X.last and X.mate, never supplied as a block gate. -/
theorem distinctWrite_isolatedCopies (φ : F  →  K) (κ : I  →  K)
    (X : RawCleanUnitState r α N) (i : Fin N) (hne : X.DistinctAt i)
    (π : Equiv.Perm (Fin 2)) :
    Wick.isolatedCopies (slotBlock r φ κ (distinctWrite X i hne π).length)
      (distinctWrite X i hne π).raw=Wick.isolatedCopies (slotBlock r φ κ X.length) X.raw := by
  let a := distinctBaseLast X i hne
  let a' := cleanMate r _ (distinctBaseRaw X i hne) a
  have ha : a.val.1=distinctSource X i := by
    dsimp only [a]
    rw [distinctBaseLast_val,cleanSelectedOriginalEdge_zero]
  have ha' : a'.val.1=distinctTarget X i := by
    dsimp only [a',a]
    rw [distinctBaseMate_val,cleanSelectedOriginalEdge_one]
  have h := distinct_isolatedCopies r φ κ X.length (distinctSource X i) (distinctTarget X i)
    (distinctCopies_ne X i hne)
    (StationaryTwoWalkSource.endpointIndex (distinctSourceEdge X i) (distinctBaseSide X i hne 0))
    (StationaryTwoWalkSource.endpointIndex (distinctTargetEdge X i) (distinctBaseSide X i hne 1))
    (distinctBaseSide X i hne) π (distinctBaseRaw X i hne) a.val a'.val ha ha'
    (cleanMate_relation r _ (distinctBaseRaw X i hne) a)
  change Wick.isolatedCopies (slotBlock r φ κ (distinctWrite X i hne π).length)
    (distinctWrite X i hne π).raw=_ at h
  rw [distinctBaseRaw_eq] at h
  exact h.trans (isolatedCopies_lengthCast r φ κ (distinctBaseLength_eq X i).symm X.raw)

theorem writeOpen_isolatedCopies (φ : F  →  K) (κ : I  →  K)
    (X : RawCleanUnitState r α N) (i : Fin N) (hs : X.source i=X.target i)
    (π : Equiv.Perm (Fin 2)) :
    Wick.isolatedCopies (slotBlock r φ κ (writeOpen X i hs π).length)
      (writeOpen X i hs π).raw=Wick.isolatedCopies (slotBlock r φ κ X.length) X.raw := by
  let b := openWriterCopy X i
  let B := cleanActiveOpenWriterBoundary r α X.length X.raw X.labels i (openWriterCopyEq X i hs)
  let S := cleanActiveOpenWriterRaw r α X.length X.raw X.labels i
  have h := open_isolatedCopies r φ κ X.length b B.layout B.side π
    (OpenClean.rawPairingEquiv r X.length b (X.length b) S)
  change Wick.isolatedCopies (slotBlock r φ κ (writeOpen X i hs π).length)
    (writeOpen X i hs π).raw=_ at h
  have hraw : (OpenClean.rawPairingEquiv r X.length b (X.length b) S)=
      rawLengthCast r (setLength_current X.length b) X.raw := by
    exact (cleanActiveOpenWriterRaw_eq r α X.length X.raw X.labels i).symm
  have hbase := congrArg
    (fun Q : RawPairing r (setLength X.length b (X.length b)) =>
      Wick.isolatedCopies (slotBlock r φ κ (setLength X.length b (X.length b))) Q) hraw
  exact h.trans (hbase.trans
    (isolatedCopies_lengthCast r φ κ (setLength_current X.length b) X.raw))

theorem unit_isolatedCopies (φ : F  →  K) (κ : I  →  K)
    (X : RawCleanUnitState r α N) (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    Wick.isolatedCopies (slotBlock r φ κ (unitWritten X i π).length)
      (unitWritten X i π).raw=Wick.isolatedCopies (slotBlock r φ κ X.length) X.raw := by
  change Wick.isolatedCopies (slotBlock r φ κ ((unitEquiv i) (π,X)).val.length)
    ((unitEquiv i) (π,X)).val.raw=_
  by_cases h : X.DistinctAt i
  · rw [unitEquiv_apply_distinct i π X h]
    exact distinctWrite_isolatedCopies φ κ X i h π
  · rw [unitEquiv_apply_same i π X (not_not.mp h)]
    exact writeOpen_isolatedCopies φ κ X i (not_not.mp h) π

theorem relation_isolatedCopies (φ : F  →  K) (κ : I  →  K)
    {T X : RawCleanUnitState r α N} {L : Fin N  →  List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=r) (α:=α) (N:=N)).Relation T L X) :
    Wick.isolatedCopies (slotBlock r φ κ X.length) X.raw=
      Wick.isolatedCopies (slotBlock r φ κ T.length) T.raw := by
  induction h with
  | nil hz => rfl
  | cons i π L a h hbefore ih =>
    exact (unit_isolatedCopies φ κ a.val i π).trans ih

theorem cleanStream_isolatedCopies (φ : F  →  K) (κ : I  →  K)
    (X : RawCleanUnitState r α N) :
    Wick.isolatedCopies (slotBlock r φ κ X.length) X.raw=
      Wick.isolatedCopies (slotBlock r φ κ (cleanStreamEquiv X).1.val.length)
        (cleanStreamEquiv X).1.val.raw :=
  (cleanStripSystem (r:=r) (α:=α) (N:=N)).encodeEquiv_invariant
    (fun X=>Wick.isolatedCopies (slotBlock r φ κ X.length) X.raw)
    (fun i π a=>unit_isolatedCopies φ κ a.val i π) X
end State
end EllipsoidFitting.Graph.MultiWalkSource.BlockSupport

namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean.BlockSupport
open InitialWrapHermite MultiWalkSource
open MultiWalkSource.RawCleanUnitState
open SourceEnergy
variable {J : Type} [Fintype J] {N : ℕ}

private def sourceBlock (τ : Copy J  →  FramedShape) : MultiWalkChart.SourceFactor τ  →  J
  | .inl ⟨i,_⟩ => i.1
  | .inr i => i.1

omit [Fintype J] in
private theorem slotEquiv_block (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (z : GlobalSlots (MultiWalkSource.degree (MultiWalkChart.sourceDegree τ (fun _=>0)) l)) :
    Components.slotBlock τ l (MultiWalkChart.slotEquiv τ (fun _=>0) l z)=
      MultiWalkSource.BlockSupport.slotBlock (MultiWalkChart.sourceDegree τ (fun _=>0))
        (sourceBlock τ) Prod.fst l z := by
  rcases z with ⟨f,v⟩
  cases f with
  | inl f =>
    cases f with
    | inl f => rcases f with ⟨i,f⟩;rfl
    | inr i => rfl
  | inr f => rfl

/-- Full original-color chart, including every source Hermite slot and
all degree-two active roots. The numerical domain is not used. -/
private theorem chart_isolatedCopies_eq (τ : Copy J  →  FramedShape) (l : Copy J  →  ℕ)
    (P : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ (fun _=>0)) l) :
    Wick.isolatedCopies (Components.slotBlock τ l)
      (MultiWalkChart.rawPairingEquiv τ (fun _=>0) l P)=
        Wick.isolatedCopies
          (MultiWalkSource.BlockSupport.slotBlock (MultiWalkChart.sourceDegree τ (fun _=>0))
            (sourceBlock τ) Prod.fst l) P := by
  have hi (b : J) : Wick.CopyIsolated (Components.slotBlock τ l)
      (MultiWalkChart.rawPairingEquiv τ (fun _=>0) l P) b  ↔ 
        Wick.CopyIsolated
          (MultiWalkSource.BlockSupport.slotBlock (MultiWalkChart.sourceDegree τ (fun _=>0))
            (sourceBlock τ) Prod.fst l) P b := by
    constructor
    · intro h z hz
      have hh := h (MultiWalkChart.slotEquiv τ (fun _=>0) l z)
      have hstart : Components.slotBlock τ l (MultiWalkChart.slotEquiv τ (fun _=>0) l z)=b :=
        (slotEquiv_block τ l z).trans hz
      have hm := hh hstart
      simpa only [MultiWalkChart.rawPairingEquiv_mate,slotEquiv_block] using hm
    · intro h z hz
      obtain ⟨z,rfl⟩ := (MultiWalkChart.slotEquiv τ (fun _=>0) l).surjective z
      have hstart := (slotEquiv_block τ l z).symm.trans hz
      have hm := h z hstart
      simpa only [MultiWalkChart.rawPairingEquiv_mate,slotEquiv_block] using hm
  ext b
  simp only [Wick.isolatedCopies,Finset.mem_filter,Finset.mem_univ,true_and,hi]

/-- The ACTUAL source State law requested by the paired palette family.
No hshape, d/m, numerical witness or block/count premise is needed. -/
theorem unit_isolatedBlocks_eq (τ : Copy J  →  FramedShape)
    (X : State τ (fun _=>0) N) (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    Wick.isolatedCopies (Components.slotBlock τ (unitWritten X i π).length)
      (actualRaw τ (fun _=>0) (unitWritten X i π))=
        Wick.isolatedCopies (Components.slotBlock τ X.length) (actualRaw τ (fun _=>0) X) := by
  change Wick.isolatedCopies (Components.slotBlock τ (unitWritten X i π).length)
    (MultiWalkChart.rawPairingEquiv τ (fun _=>0) (unitWritten X i π).length
      (unitWritten X i π).raw)=
        Wick.isolatedCopies (Components.slotBlock τ X.length)
          (MultiWalkChart.rawPairingEquiv τ (fun _=>0) X.length X.raw)
  rw [chart_isolatedCopies_eq,chart_isolatedCopies_eq]
  exact MultiWalkSource.BlockSupport.unit_isolatedCopies (sourceBlock τ) Prod.fst X i π

theorem relation_isolatedBlocks_eq (τ : Copy J  →  FramedShape)
    {T X : State τ (fun _=>0) N} {L : Fin N  →  List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=MultiWalkChart.sourceDegree τ (fun _=>0))
      (α:=MultiWalkChart.sourceAttachment τ) (N:=N)).Relation T L X) :
    Wick.isolatedCopies (Components.slotBlock τ X.length) (actualRaw τ (fun _=>0) X)=
      Wick.isolatedCopies (Components.slotBlock τ T.length) (actualRaw τ (fun _=>0) T) :=
  h.invariant (fun X=>Wick.isolatedCopies (Components.slotBlock τ X.length)
    (actualRaw τ (fun _=>0) X)) (fun i π a=>unit_isolatedBlocks_eq τ a.val i π)

theorem cleanStream_isolatedBlocks_eq (τ : Copy J  →  FramedShape)
    (X : State τ (fun _=>0) N) :
    Wick.isolatedCopies (Components.slotBlock τ X.length) (actualRaw τ (fun _=>0) X)=
      Wick.isolatedCopies (Components.slotBlock τ (cleanStreamEquiv X).1.val.length)
        (actualRaw τ (fun _=>0) (cleanStreamEquiv X).1.val) :=
  (cleanStripSystem (r:=MultiWalkChart.sourceDegree τ (fun _=>0))
    (α:=MultiWalkChart.sourceAttachment τ) (N:=N)).encodeEquiv_invariant
      (fun X=>Wick.isolatedCopies (Components.slotBlock τ X.length) (actualRaw τ (fun _=>0) X))
      (fun i π a=>unit_isolatedBlocks_eq τ a.val i π) X
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean.BlockSupport

end

/-! ## `clean_numeric_stream` -/

section

open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean
open InitialWrapHermite HorizontalSpaceSupport MultiWalkSource
open MultiWalkSource.RawCleanUnitState
variable {I : Type} [Fintype I] {N d m : ℕ}

private noncomputable def writerFreshDataEquiv (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (X : State τ s N) (i : Fin N) (π : Equiv.Perm (Fin 2)) :
    ((IntrinsicUnit X  →  TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m) × TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m) ≃
      (IntrinsicUnit (unitWritten X i π)  →  TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m) where
  toFun p z := match (writeUnitEquiv X i π).symm z with
    | .inl w => p.1 w
    | .inr _ => p.2
  invFun p := (fun z => p (writeOldUnit X i π z),p (writeNewUnit X i π))
  left_inv p := by
    apply Prod.ext
    · funext z
      change (match (writeUnitEquiv X i π).symm (writeUnitEquiv X i π (.inl z)) with
        | .inl w => p.1 w | .inr _ => p.2)=p.1 z
      rw [Equiv.symm_apply_apply]
    · change (match (writeUnitEquiv X i π).symm (writeUnitEquiv X i π (.inr (0 : Fin 1))) with
        | .inl w => p.1 w | .inr _ => p.2)=p.2
      rw [Equiv.symm_apply_apply]
  right_inv p := by
    funext z
    obtain ⟨w,rfl⟩ := (writeUnitEquiv X i π).surjective z
    cases w with
    | inl w =>
      change (match (writeUnitEquiv X i π).symm (writeUnitEquiv X i π (.inl w)) with
        | .inl q => p (writeOldUnit X i π q)
        | .inr _ => p (writeNewUnit X i π)) = p (writeUnitEquiv X i π (.inl w))
      rw [Equiv.symm_apply_apply]
      rfl
    | inr w =>
      have hw : w=(0 : Fin 1) := Subsingleton.elim _ _
      subst w
      change (match (writeUnitEquiv X i π).symm (writeUnitEquiv X i π (.inr (0 : Fin 1))) with
        | .inl q => p (writeOldUnit X i π q)
        | .inr _ => p (writeNewUnit X i π)) = p (writeUnitEquiv X i π (.inr (0 : Fin 1)))
      rw [Equiv.symm_apply_apply]
      rfl

/-- One whole package is chosen after Prop-valued Relation induction;
none of its evaluation or selector laws is inferred from cardinality. -/
structure StreamPalettePackage (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (T X : State τ s N) (d m : ℕ) where
  equiv : Numeric τ s X d m ≃ Numeric τ s T d m × (IntrinsicUnit X  →  TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m)
  retained : ∀Y,value τ s T (equiv Y).1=value τ s X Y
  reduced : ∀_Y : Numeric τ s X d m,Reduced τ s X  ↔  Reduced τ s T

private noncomputable def terminalPalettePackage (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (T : State τ s N) (hz : ∀i,T.units i=0) : StreamPalettePackage τ s T T d m where
  equiv := {
    toFun := fun Y => (Y,fun z => False.elim
      ((Nat.not_lt_zero z.2.val) (lt_of_lt_of_eq z.2.isLt (hz z.1))))
    invFun := Prod.fst
    left_inv := fun _ => rfl
    right_inv := by
      intro Y
      apply Prod.ext
      · rfl
      · funext z
        exact False.elim ((Nat.not_lt_zero z.2.val) (lt_of_lt_of_eq z.2.isLt (hz z.1))) }
  retained := fun _ => rfl
  reduced := fun _ => Iff.rfl

theorem relation_palettePackage_nonempty (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) {T X : State τ s N}
    {L : Fin N  →  List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=MultiWalkChart.sourceDegree τ s)
      (α:=MultiWalkChart.sourceAttachment τ) (N:=N)).Relation T L X) :
    Nonempty (StreamPalettePackage τ s T X d m) := by
  induction h with
  | nil hz => exact ⟨terminalPalettePackage τ s T hz⟩
  | cons i π L a h hbefore ih =>
    obtain ⟨E0⟩ := ih
    let E1 := unit_palettePackage τ s hshape a.val i π (d:=d) (m:=m)
    let E := E1.equiv.trans
      ((Equiv.prodCongr E0.equiv (Equiv.refl (TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m))).trans
        ((Equiv.prodAssoc _ _ _).trans
          (Equiv.prodCongr (Equiv.refl (Numeric τ s T d m))
            (writerFreshDataEquiv τ s a.val i π))))
    change Nonempty (StreamPalettePackage τ s T (unitWritten a.val i π) d m)
    refine ⟨⟨E,?_,?_⟩⟩
    · intro Y
      exact (E0.retained (E1.equiv Y).1).trans (E1.retained Y)
    · intro Y
      exact (E1.reduced Y).trans (E0.reduced (E1.equiv Y).1)

noncomputable def relationPalettePackage (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) {T X : State τ s N}
    {L : Fin N  →  List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=MultiWalkChart.sourceDegree τ s)
      (α:=MultiWalkChart.sourceAttachment τ) (N:=N)).Relation T L X) :
    StreamPalettePackage τ s T X d m := Classical.choice
      (relation_palettePackage_nonempty τ s hshape h)

abbrev StreamCode (τ : I  →  FramedShape) (s : I  →  Fin 2) (N : ℕ) :=
  CleanStreamCode (MultiWalkChart.sourceDegree τ s) (MultiWalkChart.sourceAttachment τ) N
abbrev StreamUnit (τ : I  →  FramedShape) (s : I  →  Fin 2) (c : StreamCode τ s N) :=
  Σi : Fin N,Fin (c.2 i).length

private noncomputable def intrinsicStreamIndexEquiv (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (X : State τ s N) : IntrinsicUnit X ≃ StreamUnit τ s (cleanStreamEquiv X) :=
  Equiv.sigmaCongrRight (fun i => finCongr (cleanStreamEquiv_units X i))

noncomputable def cleanStream_numericProductEquiv (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (X : State τ s N) :
    Numeric τ s X d m ≃ Numeric τ s (cleanStreamEquiv X).1.val d m ×
      (StreamUnit τ s (cleanStreamEquiv X)  →  TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m) :=
  (relationPalettePackage τ s hshape ((cleanStripSystem
    (r:=MultiWalkChart.sourceDegree τ s) (α:=MultiWalkChart.sourceAttachment τ)
    (N:=N)).encodeEquiv_relation X)).equiv.trans
      (Equiv.prodCongr (Equiv.refl _)
        (Equiv.arrowCongr (intrinsicStreamIndexEquiv τ s X) (Equiv.refl _)))

theorem cleanStream_retained_values (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (X : State τ s N) (Y : Numeric τ s X d m) :
    value τ s (cleanStreamEquiv X).1.val (cleanStream_numericProductEquiv τ s hshape X Y).1=
      value τ s X Y :=
  (relationPalettePackage τ s hshape ((cleanStripSystem
    (r:=MultiWalkChart.sourceDegree τ s) (α:=MultiWalkChart.sourceAttachment τ)
    (N:=N)).encodeEquiv_relation X)).retained Y

theorem cleanStream_reduced_iff (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (X : State τ s N) (Y : Numeric τ s X d m) :
    Reduced τ s X  ↔  Reduced τ s (cleanStreamEquiv X).1.val :=
  (relationPalettePackage τ s hshape ((cleanStripSystem
    (r:=MultiWalkChart.sourceDegree τ s) (α:=MultiWalkChart.sourceAttachment τ)
    (N:=N)).encodeEquiv_relation X)).reduced Y

/-- ALL oriented run labels occur on both sides exactly once. -/
noncomputable def cleanStream_numericFamilyEquiv (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    (ΣX : State τ s N,Numeric τ s X d m) ≃
      Σc : StreamCode τ s N,Numeric τ s c.1.val d m ×
        (StreamUnit τ s c  →  TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m) :=
  Equiv.sigmaCongr cleanStreamEquiv (fun X => cleanStream_numericProductEquiv τ s hshape X)

noncomputable def cleanStream_reducedNumericFamilyEquiv (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) :
    {p : ΣX : State τ s N,Numeric τ s X d m // Reduced τ s p.1} ≃
      {p : Σc : StreamCode τ s N,Numeric τ s c.1.val d m ×
        (StreamUnit τ s c  →  TwoTraceLeading.FlatTwoPath.CleanNumeric.Fresh d m) // Reduced τ s p.1.1.val} :=
  Equiv.subtypeEquiv (cleanStream_numericFamilyEquiv τ s hshape)
    (fun p => cleanStream_reduced_iff τ s hshape p.1 p.2)

theorem relation_signedMass (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) {T X : State τ s N}
    {L : Fin N  →  List (Equiv.Perm (Fin 2))}
    (h : (cleanStripSystem (r:=MultiWalkChart.sourceDegree τ s)
      (α:=MultiWalkChart.sourceAttachment τ) (N:=N)).Relation T L X)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    signedMass (m:=m) τ s X kind=(orientedUnitMass d m)^(∑i : Fin N,(L i).length)*
      signedMass (m:=m) τ s T kind := by
  have hm := h.weight (fun Z => signedMass (m:=m) τ s Z kind)
    (fun _ _ => orientedUnitMass d m)
    (fun i π z => unit_signedMass τ s hshape z.val i π kind) (fun _ _ _ _ => rfl)
  rw [Finset.prod_pow_eq_pow_sum] at hm
  exact hm.trans (mul_comm _ _)

theorem cleanStream_signedMass (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b)) (X : State τ s N)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    signedMass (m:=m) τ s X kind=
      (orientedUnitMass d m)^(∑i : Fin N,((cleanStreamEquiv X).2 i).length)*
        signedMass (m:=m) τ s (cleanStreamEquiv X).1.val kind :=
  relation_signedMass τ s hshape ((cleanStripSystem
    (r:=MultiWalkChart.sourceDegree τ s) (α:=MultiWalkChart.sourceAttachment τ)
    (N:=N)).encodeEquiv_relation X) kind

section CompleteActualFamily
variable (τ : I  →  FramedShape) (s : I  →  Fin 2)
    (hshape : ∀b,ProperHorizontalShape (τ b))
noncomputable local instance sourceClean79MultiRawFintype (l : I  →  ℕ) :
    Fintype (MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s) l) := Fintype.ofFinite _
noncomputable local instance sourceClean79ActualRawFintype (l : I  →  ℕ) :
    Fintype (RawPairing τ l s) := Fintype.ofFinite _
noncomputable local instance sourceClean79FixedCodeFintype (n : ℕ) (l : I  →  ℕ) :
    Fintype {c : StreamCode τ s n // cleanStreamProfile c=l} := Fintype.ofFinite _

omit [Fintype I] in
private theorem noSingletonRows_iff (l : I  →  ℕ)
    (P : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s) l) :
    MultiWalkSource.NoSingletonRows (MultiWalkChart.sourceDegree τ s)
      (MultiWalkChart.sourceAttachment τ) l P  ↔ 
    NoSingletonPhysicalRows τ l s (MultiWalkChart.rawPairingEquiv τ s l P) := by
  unfold MultiWalkSource.NoSingletonRows NoSingletonPhysicalRows
  rw [MultiWalkChart.rowSetoid_eq]

private theorem rawReducedMass_rows_filter (hshape : ∀b,ProperHorizontalShape (τ b)) (l : I  →  ℕ)
    (P : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s) l)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    rawReducedMass (m:=m) τ s l (MultiWalkChart.rawPairingEquiv τ s l P) kind=
      if MultiWalkSource.NoSingletonRows (MultiWalkChart.sourceDegree τ s)
        (MultiWalkChart.sourceAttachment τ) l P then
          rawReducedMass (m:=m) τ s l (MultiWalkChart.rawPairingEquiv τ s l P) kind else 0 := by
  by_cases hr : MultiWalkSource.NoSingletonRows (MultiWalkChart.sourceDegree τ s)
      (MultiWalkChart.sourceAttachment τ) l P
  · rw [ite_eq_left hr]
  rw [ite_eq_right hr]
  by_cases hn : Stationary.ActualNoLeadingOn τ l s Finset.univ
      (MultiWalkChart.rawPairingEquiv τ s l P)
  <;> by_cases hl : Stationary.ActualNoLaterSingletonOn τ l s Finset.univ
      (MultiWalkChart.rawPairingEquiv τ s l P)
  · let : IsEmpty (GeneratedLabels τ l s (MultiWalkChart.rawPairingEquiv τ s l P) d m) := ⟨fun Y =>
      hr ((noSingletonRows_iff τ s l P).mpr
        (Stationary.GeneratedLabels.common_reduced_domain τ l s _ Y hshape hn hl).1)⟩
    simp [rawReducedMass,Stationary.actualSignedRootMass]
  all_goals simp [rawReducedMass,Stationary.actualNoLeadingIndicator,
    Stationary.actualNoLaterSingletonIndicator,hn,hl]

private theorem fixedLength_signedMass (l : I → ℕ)
    (z : {X : State τ s N //X.length=l})
    (kind : I → VerticalDiagonalMixedRootWick.RootKind d) :
    signedMass (m:=m) τ s z.val kind = rawReducedMass (m:=m) τ s l
      (MultiWalkChart.rawPairingEquiv τ s l (fixedLengthRaw l z)) kind := by
  rcases z with ⟨⟨k,P,E,hr⟩,hk⟩
  cases hk
  change signedMass (m:=m) τ s {length:=k,raw:=P,labels:=E,rows:=hr} kind =
    rawReducedMass (m:=m) τ s k (MultiWalkChart.rawPairingEquiv τ s k P) kind
  exact signedMass_eq_original τ s _ kind

private theorem decoded_signedMass (hshape : ∀b,ProperHorizontalShape (τ b)) (l : I  →  ℕ)
    (c : {c : StreamCode τ s N // cleanStreamProfile c=l})
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    rawReducedMass (m:=m) τ s l
      (MultiWalkChart.rawPairingEquiv τ s l
        (fixedLengthRaw l ((cleanStreamEquiv_fixedLength l).symm c))) kind=
      (orientedUnitMass d m)^(∑i : Fin N,(c.val.2 i).length)*
        signedMass (m:=m) τ s c.val.1.val kind := by
  let X := ((cleanStreamEquiv_fixedLength l).symm c).val
  have hx := ((cleanStreamEquiv_fixedLength l).symm c).property
  have he : cleanStreamEquiv X=c.val :=
    congrArg Subtype.val ((cleanStreamEquiv_fixedLength l).apply_symm_apply c)
  have hm := cleanStream_signedMass (m:=m) τ s hshape X kind
  have hraw : signedMass (m:=m) τ s X kind=
      rawReducedMass (m:=m) τ s l
        (MultiWalkChart.rawPairingEquiv τ s l
          (fixedLengthRaw l ((cleanStreamEquiv_fixedLength l).symm c))) kind := by
    exact fixedLength_signedMass τ s l ((cleanStreamEquiv_fixedLength l).symm c) kind
  rw [he] at hm
  exact hraw.symm.trans hm

/-- Complete original raw and numerical family, with its genuine joint
profile and its once-only ALL-run-label normalization. No abs is taken. -/
theorem actualNoLeadingRowsSignedMass_eq_complete_cleanStreams (hshape : ∀b,ProperHorizontalShape (τ b)) (l : I  →  ℕ)
    (kind : I  →  VerticalDiagonalMixedRootWick.RootKind d) :
    Stationary.actualNoLeadingRowsSignedMass (m:=m) τ l s Finset.univ kind=
      ∑n : Fin ((∑b : I,l b)+1),
        (∑c : {c : StreamCode τ s n.val // cleanStreamProfile c=l},
          (orientedUnitMass d m)^(∑i : Fin n.val,(c.val.2 i).length)*
            signedMass (m:=m) τ s c.val.1.val kind)/
          ((2^n.val*n.val.factorial : ℕ) : ℝ) := by
  let f : MultiWalkSource.RawPairing (MultiWalkChart.sourceDegree τ s) l  →  ℝ := fun P =>
    rawReducedMass (m:=m) τ s l (MultiWalkChart.rawPairingEquiv τ s l P) kind
  have he := (MultiWalkChart.rawPairingEquiv τ s l).sum_comp
    (fun P => rawReducedMass (m:=m) τ s l P kind)
  have hrows : (∑P,f P)=∑P,if MultiWalkSource.NoSingletonRows
      (MultiWalkChart.sourceDegree τ s) (MultiWalkChart.sourceAttachment τ) l P then f P else 0 := by
    apply Finset.sum_congr rfl
    intro P _
    exact rawReducedMass_rows_filter τ s hshape l P kind
  change (∑P : RawPairing τ l s,rawReducedMass (m:=m) τ s l P kind)=_
  rw [←he,hrows,MultiWalkSource.RawCleanUnitState.sum_raw_rows_eq_complete_cleanStreams]
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  exact decoded_signedMass τ s hshape l c kind

end CompleteActualFamily
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.SourceClean

end
