import graph.core.prefix
import graph.varying.word
import graph.core.adaptive_pair_stream
import graph.chronological.compact_atomic_run

/-!
# Prefix atomic event

This module collects the following parts, each in its own section:

- `prefix_data_transport`: Transport of actual prefix-local data across different tree words
- `prefix_next_block`: The same next source block across different input words
- `prefix_next_address`: Actual raw next-row and entering-address synchronization
- `prefix_nonfirst_geometry`: The actual non-F source geometry for the prefix-local forest
- `prefix_atomic_event`: Actual compact events for the prefix-local source order
-/

/-! ## `prefix_data_transport` -/

section

/-!
# Transport of actual prefix-local data across different tree words

The raw local rank and entering address are literal functions of one tree,
one raw block cut, and one row index.  Equality of already revealed block
trees and raw cut metadata therefore identifies them even when all other
input trees differ.  No common entering address is assumed.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.PrefixLocal

noncomputable def shapeRankAt (τ : BipartiteShape) (E : Finset τ.Vertex) (r : ℕ) : ℕ :=
  if hr : r < τ.squares then
    if hb : (.inl (⟨r,hr⟩ : Fin τ.squares) : τ.Vertex) ∉ E then rank τ E ⟨⟨r,hr⟩,hb⟩
    else 0
  else 0

noncomputable def treeRawRank (t : Quantitative.DerivationTree)
    (K : Finset (ℕ ⊕ ℕ)) (r : ℕ) : ℕ :=
  shapeRankAt (Cactus.encode t).toShape (cutOfRaw (Cactus.encode t).toShape K) r

noncomputable def treeRowNumbering (t : Quantitative.DerivationTree)
    (a : Fin (Cactus.encode t).toShape.squares) :
    (Cactus.encode t).toShape.RowSlot a ≃ Fin 4 :=
  Fintype.equivFinOfCardEq (by
    simp only [BipartiteShape.RowSlot,Fintype.card_sigma,Fintype.card_fin]
    exact Cactus.encode_row_sum t a)

noncomputable def treeEnterAt (t : Quantitative.DerivationTree)
    (E : Finset (Cactus.encode t).toShape.Vertex) (r : ℕ) : ℕ × ℕ :=
  if _hz : r = 0 then (0,0)
  else if hr : r < (Cactus.encode t).toShape.squares then
    let fallback := fun a => (treeRowNumbering t a).symm 0
    if hb : (.inl (⟨r,hr⟩ : Fin (Cactus.encode t).toShape.squares) :
        (Cactus.encode t).toShape.Vertex) ∉ E then
      let s := enter _ E fallback ⟨⟨r,hr⟩,hb⟩
      (s.1.val,s.2.val)
    else let s := fallback ⟨r,hr⟩; (s.1.val,s.2.val)
  else (0,0)

noncomputable def treeRawEnter (t : Quantitative.DerivationTree)
    (K : Finset (ℕ ⊕ ℕ)) (r : ℕ) : ℕ × ℕ :=
  treeEnterAt t (cutOfRaw (Cactus.encode t).toShape K) r

end EllipsoidFitting.Graph.OriginalEstimatesProof.PrefixLocal

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

@[simp] theorem rowFiberNumbering_eq_tree {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (b : SquareOccurrence (Shapes ts)) :
    rowFiberNumbering ts b = PrefixLocal.treeRowNumbering (ts b.1) b.2 := rfl

theorem prefixLocalRank_eq_treeRawRank {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) :
    prefixLocalRank ts D b = PrefixLocal.treeRawRank (ts b.1) (prefixRawCuts ts D b.1) b.2.val := by
  have hcut := PrefixLocal.cutOfRaw_rawCut (Shapes ts b.1) (prefixBlockCut ts D b.1)
  have hraw : PrefixLocal.treeRawRank (ts b.1) (prefixRawCuts ts D b.1) b.2.val =
      PrefixLocal.shapeRankAt (Shapes ts b.1) (prefixBlockCut ts D b.1) b.2.val :=
    congrArg (fun E => PrefixLocal.shapeRankAt (Shapes ts b.1) E b.2.val) hcut
  rw [hraw]
  by_cases hb : (.inl b : Vertex ts) ∉ D
  · have hlocal : (.inl b.2 : (Shapes ts b.1).Vertex) ∉ prefixBlockCut ts D b.1 :=
      fun hm => hb ((mem_prefixBlockCut ts D b.1 (.inl b.2)).mp hm)
    unfold prefixLocalRank PrefixLocal.shapeRankAt
    rw [dite_eq_left hb,dite_eq_left b.2.isLt,dite_eq_left hlocal]
    rfl
  · have hlocal : ¬(.inl b.2 : (Shapes ts b.1).Vertex) ∉ prefixBlockCut ts D b.1 := by
      intro hn
      exact hb (fun hm => hn ((mem_prefixBlockCut ts D b.1 (.inl b.2)).mpr hm))
    unfold prefixLocalRank PrefixLocal.shapeRankAt
    rw [dite_eq_right hb,dite_eq_left b.2.isLt,dite_eq_right hlocal]

theorem prefixCanonicalEnter_eq_treeRawEnter {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) :
    ((prefixCanonicalEnter ts D b).1.val,(prefixCanonicalEnter ts D b).2.val) =
      PrefixLocal.treeRawEnter (ts b.1) (prefixRawCuts ts D b.1) b.2.val := by
  have hcut := PrefixLocal.cutOfRaw_rawCut (Shapes ts b.1) (prefixBlockCut ts D b.1)
  have hraw : PrefixLocal.treeRawEnter (ts b.1) (prefixRawCuts ts D b.1) b.2.val =
      PrefixLocal.treeEnterAt (ts b.1) (prefixBlockCut ts D b.1) b.2.val :=
    congrArg (fun E => PrefixLocal.treeEnterAt (ts b.1) E b.2.val) hcut
  rw [hraw]
  by_cases hz : b.2.val = 0
  · rw [prefixCanonicalEnter_zero_raw ts D b hz]
    unfold PrefixLocal.treeEnterAt
    rw [dite_eq_left hz]
  · have hi : ¬PrefixIncoming ts D b := fun hi =>
      hz ((prefixIncoming_iff_raw ts D b).mp hi).1
    have he : prefixCanonicalEnter ts D b = prefixLocalEnter ts D b :=
      dite_eq_right (α := RowFiber ts b) hz
    rw [he]
    unfold PrefixLocal.treeEnterAt
    rw [dite_eq_right hz,dite_eq_left b.2.isLt]
    by_cases hb : (.inl b : Vertex ts) ∉ D
    · have hlocal : (.inl b.2 : (Shapes ts b.1).Vertex) ∉ prefixBlockCut ts D b.1 :=
        fun hm => hb ((mem_prefixBlockCut ts D b.1 (.inl b.2)).mp hm)
      have henter : prefixLocalEnter ts D b =
          PrefixLocal.enter _ _ (fun a => (rowFiberNumbering ts ⟨b.1,a⟩).symm 0)
            (prefixLocalRow ts D b hb) := by
        unfold prefixLocalEnter
        exact (dite_eq_left (α := RowFiber ts b) hb).trans
          (dite_eq_right (α := RowFiber ts b) hi)
      rw [henter,dite_eq_left hlocal]
      rfl
    · have hlocal : ¬(.inl b.2 : (Shapes ts b.1).Vertex) ∉ prefixBlockCut ts D b.1 := by
        intro hn
        exact hb (fun hm => hn ((mem_prefixBlockCut ts D b.1 (.inl b.2)).mpr hm))
      have he : prefixLocalEnter ts D b = (rowFiberNumbering ts b).symm 0 := by
        unfold prefixLocalEnter
        exact dite_eq_right (α := RowFiber ts b) hb
      rw [he,dite_eq_right hlocal]
      rfl

/-- Revealing one tree plus its shared raw cut derives local rank equality;
all other word entries may differ. -/
theorem prefixLocalRank_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (_hi : a.1 = b.1) (hr : a.2.val = b.2.val)
    (ht : ts a.1 = us b.1) (hcut : prefixRawCuts ts D a.1 = prefixRawCuts us E b.1) :
    prefixLocalRank ts D a = prefixLocalRank us E b := by
  rw [prefixLocalRank_eq_treeRawRank,prefixLocalRank_eq_treeRawRank,ht,hcut,hr]

/-- The actual entering address, including its Hermite ordinal, is derived
from the revealed source tree and literal raw cut. -/
theorem prefixCanonicalEnter_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hi : a.1 = b.1) (hr : a.2.val = b.2.val)
    (ht : ts a.1 = us b.1) (hcut : prefixRawCuts ts D a.1 = prefixRawCuts us E b.1) :
    rawSlot (rowFiberSlot ts a (prefixCanonicalEnter ts D a)) =
      rawSlot (rowFiberSlot us b (prefixCanonicalEnter us E b)) := by
  have he : ((prefixCanonicalEnter ts D a).1.val,(prefixCanonicalEnter ts D a).2.val) =
      ((prefixCanonicalEnter us E b).1.val,(prefixCanonicalEnter us E b).2.val) := by
    rw [prefixCanonicalEnter_eq_treeRawEnter,prefixCanonicalEnter_eq_treeRawEnter,ht,hcut,hr]
  exact Prod.ext hi (Prod.ext hr he)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_next_block` -/

section

/-!
# The same next source block across different input words

Source readiness is tested against a shared raw decoded-row set and raw
cut metadata. Revealed blocks have equal trees. An unrevealed source block
has an available uncut row0, so its readiness is independent of its unknown
tree. The actual least-rank source rows therefore have the same block id.
These are explicit parser-state conditions, not an assumed decoder or an
assumed equality of next addresses.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev RawRow (k : ℕ) := Fin k × ℕ

def rawRow {k : ℕ} {ts : Fin k → Quantitative.DerivationTree}
    (b : SquareOccurrence (Shapes ts)) : RawRow k := (b.1,b.2.val)

noncomputable def prefixSourceRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (N : Fin k → Prop) :
    Finset (SquareOccurrence (Shapes ts)) :=
  Finset.univ.filter (fun b => N b.1 ∧ (.inl b : Vertex ts) ∉ D)

noncomputable def prefixDecodedRows {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (S : Finset (RawRow k)) :
    Finset (SquareOccurrence (Shapes ts)) := Finset.univ.filter (fun b => rawRow b ∈ S)

noncomputable def nextPrefixRow {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (N : Fin k → Prop) (S : Finset (RawRow k)) : Option (SquareOccurrence (Shapes ts)) :=
  nextUndecodedRow ts (prefixSourceRows ts D N) (prefixRank ts D) (prefixDecodedRows ts S)

theorem prefixSourceRows_mem {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (N : Fin k → Prop) (b : SquareOccurrence (Shapes ts)) :
    b ∈ prefixSourceRows ts D N ↔ N b.1 ∧ (.inl b : Vertex ts) ∉ D := by
  constructor
  · intro hb
    exact (Finset.mem_filter.mp hb).2
  · intro hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩

@[simp] theorem prefix_candidate_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (N : Fin k → Prop) (S : Finset (RawRow k)) (b : SquareOccurrence (Shapes ts)) :
    b ∈ prefixSourceRows ts D N \ prefixDecodedRows ts S ↔
      N b.1 ∧ (.inl b : Vertex ts) ∉ D ∧ rawRow b ∉ S := by
  constructor
  · intro h
    obtain ⟨hA,hS⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hN,hD⟩ := (Finset.mem_filter.mp hA).2
    exact ⟨hN,hD,fun h => hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
  · rintro ⟨hN,hD,hS⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hN,hD⟩,
      fun h => hS (Finset.mem_filter.mp h).2⟩

def PrefixBlockReady {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (N : Fin k → Prop) (S : Finset (RawRow k)) (j : Fin k) : Prop :=
  ∃ r : Fin (Shapes ts j).squares,
    (⟨j,r⟩ : SquareOccurrence (Shapes ts)) ∈ prefixSourceRows ts D N \ prefixDecodedRows ts S

theorem prefixBlockReady_iff_raw {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (N : Fin k → Prop) (S : Finset (RawRow k)) (j : Fin k) :
    PrefixBlockReady ts D N S j ↔ N j ∧ ∃ r : ℕ,
      r < (Shapes ts j).squares ∧ (.inl r : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D j ∧ (j,r) ∉ S := by
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨hN,hD,hS⟩ := (prefix_candidate_iff ts D N S ⟨j,r⟩).mp hr
    refine ⟨hN,r,r.isLt,?_,hS⟩
    have hraw := (mem_prefixRawCuts_iff ts D j (.inl r)).not
    exact hraw.mpr hD
  · rintro ⟨hN,r,hr,hD,hS⟩
    let a : Fin (Shapes ts j).squares := ⟨r,hr⟩
    have hraw := (mem_prefixRawCuts_iff ts D j (.inl a)).not
    refine ⟨a,(prefix_candidate_iff ts D N S ⟨j,a⟩).mpr ⟨hN,hraw.mp hD,hS⟩⟩

theorem prefixBlockReady_iff_of_row0_available {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (N : Fin k → Prop) (S : Finset (RawRow k)) (j : Fin k)
    (hroot : N j → (.inl 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D j ∧ (j,0) ∉ S) :
    PrefixBlockReady ts D N S j ↔ N j := by
  rw [prefixBlockReady_iff_raw]
  constructor
  · exact And.left
  · intro hN
    obtain ⟨hD,hS⟩ := hroot hN
    exact ⟨hN,0,(prefixBoundaryRow ts j).2.isLt,hD,hS⟩

/-- Actual readiness is invariant for known block trees and for unknown
blocks whose raw row0 is still available. -/
theorem prefixBlockReady_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (N : Fin k → Prop) (S : Finset (RawRow k)) (I : Finset (Fin k))
    (hknown : ∀ j ∈ I, ts j = us j)
    (hcut : ∀ j, prefixRawCuts ts D j = prefixRawCuts us E j)
    (hunknown : ∀ j ∉ I, N j →
      (.inl 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D j ∧ (j,0) ∉ S) (j : Fin k) :
    PrefixBlockReady ts D N S j ↔ PrefixBlockReady us E N S j := by
  by_cases hj : j ∈ I
  · rw [prefixBlockReady_iff_raw,prefixBlockReady_iff_raw]
    have ht := hknown j hj
    have hs : (Shapes ts j).squares = (Shapes us j).squares := by
      change (Cactus.encode (ts j)).squares = (Cactus.encode (us j)).squares
      rw [ht]
    rw [hs,hcut j]
  · have hu : N j → (.inl 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts us E j ∧ (j,0) ∉ S := by
      intro hN
      simpa only [← hcut j] using hunknown j hj hN
    rw [prefixBlockReady_iff_of_row0_available ts D N S j (hunknown j hj),
      prefixBlockReady_iff_of_row0_available us E N S j hu]

theorem nextPrefixRow_block_min {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (N : Fin k → Prop) (S : Finset (RawRow k)) (a : SquareOccurrence (Shapes ts))
    (hn : nextPrefixRow ts D N S = some a) :
    PrefixBlockReady ts D N S a.1 ∧
      ∀ j, PrefixBlockReady ts D N S j → a.1.val ≤ j.val := by
  have hs := nextUndecodedRow_spec ts (prefixSourceRows ts D N) (prefixRank ts D)
    (prefixDecodedRows ts S) a hn
  refine ⟨⟨a.2,hs.1⟩,?_⟩
  rintro j ⟨r,hr⟩
  have hmin := hs.2 ⟨j,r⟩ hr
  by_contra hnot
  have hjlt : (⟨j,r⟩ : SquareOccurrence (Shapes ts)).1.val < a.1.val := by
    change j.val < a.1.val
    omega
  have hlt := prefixRank_lt_of_block_lt ts D ⟨j,r⟩ a hjlt
  omega

/-- The next source BLOCK is derived from the common known-tree dictionary
and cut/state metadata. No next-block equality is supplied by the caller. -/
theorem nextPrefixRow_block_eq_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (N : Fin k → Prop) (S : Finset (RawRow k)) (I : Finset (Fin k))
    (hknown : ∀ j ∈ I, ts j = us j)
    (hcut : ∀ j, prefixRawCuts ts D j = prefixRawCuts us E j)
    (hunknown : ∀ j ∉ I, N j →
      (.inl 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D j ∧ (j,0) ∉ S)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hn : nextPrefixRow ts D N S = some a) (hm : nextPrefixRow us E N S = some b) : a.1 = b.1 := by
  have hA := nextPrefixRow_block_min ts D N S a hn
  have hB := nextPrefixRow_block_min us E N S b hm
  have hab := hA.2 b.1 ((prefixBlockReady_varying_word ts us D E N S I hknown hcut hunknown b.1).mpr hB.1)
  have hba := hB.2 a.1 ((prefixBlockReady_varying_word ts us D E N S I hknown hcut hunknown a.1).mp hA.1)
  exact Fin.ext (by omega)

/-- Restricting source support to the actual non-F tags uses exactly the
literal source set above, so this block synchronization applies to the
actual non-F adaptive exploration. -/
theorem prefixSourceRows_nonfirst {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (p : TraceOverlapPattern (Shapes ts)) :
    prefixSourceRows ts D (fun j => ¬FirstBlockStep p j) = regularNonfirstRows ts D p := by
  ext b
  constructor
  · intro hb
    obtain ⟨hN,hD⟩ := (prefixSourceRows_mem ts D (fun j => ¬FirstBlockStep p j) b).mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD⟩,hN⟩
  · intro hb
    obtain ⟨hr,hN⟩ := Finset.mem_filter.mp hb
    exact (prefixSourceRows_mem ts D (fun j => ¬FirstBlockStep p j) b).mpr
      ⟨hN,(Finset.mem_filter.mp hr).2⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_next_address` -/

section

/-!
# Actual raw next-row and entering-address synchronization

The same raw metadata and revealed dictionary derive the next row address
across different input words. In a still unknown source block it is
necessarily row0 with literal boundary entering slot (circle0, ordinal0).
In a known block, the injective canonical local rank and the revealed tree
derive the source row and entering address. No address equality or global
varying-word decoder is a premise.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem prefixLocalRank_injective_on_block {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (j : Fin k)
    (a b : Fin (Shapes ts j).squares)
    (ha : (.inl (⟨j,a⟩ : SquareOccurrence (Shapes ts)) : Vertex ts) ∉ D)
    (hb : (.inl (⟨j,b⟩ : SquareOccurrence (Shapes ts)) : Vertex ts) ∉ D)
    (he : prefixLocalRank ts D ⟨j,a⟩ = prefixLocalRank ts D ⟨j,b⟩) : a = b := by
  unfold prefixLocalRank at he
  rw [dite_eq_left ha,dite_eq_left hb] at he
  exact congrArg Subtype.val (PrefixLocal.rank_injective _ _ he)

theorem prefixLocalRank_boundary_zero {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) (j : Fin k)
    (hj : (.inl (prefixBoundaryRow ts j) : Vertex ts) ∉ D) :
    prefixLocalRank ts D (prefixBoundaryRow ts j) = 0 := by
  let a := prefixLocalRow ts D (prefixBoundaryRow ts j) hj
  have hroot : PrefixLocal.root _ _ a = a := by
    apply Subtype.ext
    apply Fin.ext
    have hmin := PrefixLocal.root_le _ _ a a Relation.ReflTransGen.refl
    change (PrefixLocal.root _ _ a).val.val ≤ 0 at hmin
    change (PrefixLocal.root _ _ a).val.val = 0
    omega
  have hd := PrefixLocal.distance_root _ _ a
  rw [hroot] at hd
  unfold prefixLocalRank
  rw [dite_eq_left hj]
  change PrefixLocal.distance _ _ a * ((Shapes ts j).squares+1) + 0 = 0
  rw [hd]
  simp only [Nat.zero_mul,Nat.zero_add]

theorem nextPrefixRow_local_min {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (N : Fin k → Prop) (S : Finset (RawRow k)) (a b : SquareOccurrence (Shapes ts))
    (hn : nextPrefixRow ts D N S = some a)
    (hb : b ∈ prefixSourceRows ts D N \ prefixDecodedRows ts S) (hi : a.1 = b.1) :
    prefixLocalRank ts D a ≤ prefixLocalRank ts D b := by
  have hmin := (nextUndecodedRow_spec ts (prefixSourceRows ts D N) (prefixRank ts D)
    (prefixDecodedRows ts S) a hn).2 b hb
  unfold prefixRank at hmin
  rw [hi] at hmin
  omega

@[simp] theorem prefix_candidate_iff_raw {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (N : Fin k → Prop) (S : Finset (RawRow k)) (b : SquareOccurrence (Shapes ts)) :
    b ∈ prefixSourceRows ts D N \ prefixDecodedRows ts S ↔
      N b.1 ∧ (.inl b.2.val : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D b.1 ∧ rawRow b ∉ S := by
  rw [prefix_candidate_iff]
  have hraw := (mem_prefixRawCuts_iff ts D b.1 (.inl b.2)).not
  constructor
  · rintro ⟨hN,hD,hS⟩
    exact ⟨hN,hraw.mpr hD,hS⟩
  · rintro ⟨hN,hD,hS⟩
    exact ⟨hN,hraw.mp hD,hS⟩

/-- Transport a candidate by literal row address and common cuts. Its
shape may differ provided this particular row exists on both sides. -/
theorem prefix_candidate_transport {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (N : Fin k → Prop) (S : Finset (RawRow k))
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hi : a.1 = b.1) (hr : a.2.val = b.2.val)
    (hcut : prefixRawCuts ts D a.1 = prefixRawCuts us E b.1) :
    a ∈ prefixSourceRows ts D N \ prefixDecodedRows ts S ↔
      b ∈ prefixSourceRows us E N \ prefixDecodedRows us S := by
  rw [prefix_candidate_iff_raw,prefix_candidate_iff_raw]
  change N a.1 ∧ (.inl a.2.val : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D a.1 ∧ (a.1,a.2.val) ∉ S ↔
    N b.1 ∧ (.inl b.2.val : ℕ ⊕ ℕ) ∉ prefixRawCuts us E b.1 ∧ (b.1,b.2.val) ∉ S
  have hrow : (a.1,a.2.val) = (b.1,b.2.val) := Prod.ext hi hr
  constructor
  · rintro ⟨hN,hK,hS⟩
    exact ⟨hi ▸ hN,by simpa only [hcut,hr] using hK,hrow ▸ hS⟩
  · rintro ⟨hN,hK,hS⟩
    exact ⟨hi.symm ▸ hN,by simpa only [hcut,hr] using hK,hrow.symm ▸ hS⟩

/-- An unknown source block with available raw row0 is always entered at
that exact row. This conclusion does not require revealing its tree. -/
theorem nextPrefixRow_row_zero_of_available {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (N : Fin k → Prop) (S : Finset (RawRow k)) (a : SquareOccurrence (Shapes ts))
    (hn : nextPrefixRow ts D N S = some a)
    (hroot : N a.1 → (.inl 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D a.1 ∧ (a.1,0) ∉ S) :
    a.2.val = 0 := by
  have ha := (nextUndecodedRow_spec ts (prefixSourceRows ts D N) (prefixRank ts D)
    (prefixDecodedRows ts S) a hn).1
  obtain ⟨hN,haD,haS⟩ := (prefix_candidate_iff ts D N S a).mp ha
  obtain ⟨hzD,hzS⟩ := hroot hN
  let z := prefixBoundaryRow ts a.1
  have hz : z ∈ prefixSourceRows ts D N \ prefixDecodedRows ts S :=
    (prefix_candidate_iff_raw ts D N S z).mpr ⟨hN,hzD,hzS⟩
  have hzReg := ((prefix_candidate_iff ts D N S z).mp hz).2.1
  have hmin := nextPrefixRow_local_min ts D N S a z hn hz rfl
  have hzero := prefixLocalRank_boundary_zero ts D a.1 hzReg
  change prefixLocalRank ts D z = 0 at hzero
  have hrank : prefixLocalRank ts D a = prefixLocalRank ts D z := by omega
  have he := prefixLocalRank_injective_on_block ts D a.1 a.2 z.2 haD hzReg hrank
  exact congrArg Fin.val he

/-- With common raw cut/state metadata and an equal revealed dictionary,
the selected source row and its entering slot are derived across words.
Unknown blocks use their canonical literal boundary address. -/
theorem nextPrefixRow_raw_address_eq_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (N : Fin k → Prop) (S : Finset (RawRow k)) (I : Finset (Fin k))
    (hknown : ∀ j ∈ I, ts j = us j)
    (hcut : ∀ j, prefixRawCuts ts D j = prefixRawCuts us E j)
    (hunknown : ∀ j ∉ I, N j →
      (.inl 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D j ∧ (j,0) ∉ S)
    (a : SquareOccurrence (Shapes ts)) (b : SquareOccurrence (Shapes us))
    (hn : nextPrefixRow ts D N S = some a) (hm : nextPrefixRow us E N S = some b) :
    rawSlot (rowFiberSlot ts a (prefixCanonicalEnter ts D a)) =
      rawSlot (rowFiberSlot us b (prefixCanonicalEnter us E b)) := by
  have hblock := nextPrefixRow_block_eq_varying_word ts us D E N S I hknown hcut hunknown a b hn hm
  by_cases hI : a.1 ∈ I
  · have ht : ts a.1 = us b.1 := (hknown a.1 hI).trans (congrArg us hblock)
    have hbI : b.1 ∈ I := hblock ▸ hI
    have htb : ts b.1 = us b.1 := hknown b.1 hbI
    have ha := (nextUndecodedRow_spec ts (prefixSourceRows ts D N) (prefixRank ts D)
      (prefixDecodedRows ts S) a hn).1
    have hb := (nextUndecodedRow_spec us (prefixSourceRows us E N) (prefixRank us E)
      (prefixDecodedRows us S) b hm).1
    have hsa : a.2.val < (Shapes us a.1).squares := by
      change a.2.val < (Cactus.encode (us a.1)).squares
      rw [← hknown a.1 hI]
      exact a.2.isLt
    have hsb : b.2.val < (Shapes ts b.1).squares := by
      change b.2.val < (Cactus.encode (ts b.1)).squares
      have hbound := b.2.isLt
      change b.2.val < (Cactus.encode (us b.1)).squares at hbound
      simpa only [htb] using hbound
    let a' : SquareOccurrence (Shapes us) := ⟨a.1,⟨a.2.val,hsa⟩⟩
    let b' : SquareOccurrence (Shapes ts) := ⟨b.1,⟨b.2.val,hsb⟩⟩
    have ha' := (prefix_candidate_transport ts us D E N S a a' rfl rfl (hcut a.1)).mp ha
    have hb' := (prefix_candidate_transport ts us D E N S b' b rfl rfl (hcut b.1)).mpr hb
    have hminA := nextPrefixRow_local_min ts D N S a b' hn hb' hblock
    have hminB := nextPrefixRow_local_min us E N S b a' hm ha' hblock.symm
    have hArank := prefixLocalRank_varying_word ts us D E a a' rfl rfl (hknown a.1 hI) (hcut a.1)
    have hBrank := prefixLocalRank_varying_word ts us D E b' b rfl rfl
      htb (hcut b.1)
    have hranks : prefixLocalRank ts D a = prefixLocalRank ts D b' := by omega
    have hraw : a.2.val = b.2.val := by
      rcases a with ⟨i,r⟩
      rcases b with ⟨j,s⟩
      change i = j at hblock
      subst j
      have har := ((prefix_candidate_iff ts D N S ⟨i,r⟩).mp ha).2.1
      have hbr := ((prefix_candidate_iff ts D N S b').mp hb').2.1
      exact congrArg Fin.val (prefixLocalRank_injective_on_block ts D i r b'.2 har hbr hranks)
    exact prefixCanonicalEnter_varying_word ts us D E a b hblock hraw ht
      ((hcut a.1).trans (congrArg (prefixRawCuts us E) hblock))
  · have haz := nextPrefixRow_row_zero_of_available ts D N S a hn (hunknown a.1 hI)
    have hunknownB : N b.1 → (.inl 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts us E b.1 ∧ (b.1,0) ∉ S := by
      intro hN
      have hbI : b.1 ∉ I := by simpa only [← hblock] using hI
      simpa only [← hcut b.1] using hunknown b.1 hbI hN
    have hbz := nextPrefixRow_row_zero_of_available us E N S b hm hunknownB
    have he := (prefixCanonicalEnter_zero_raw ts D a haz).trans
      (prefixCanonicalEnter_zero_raw us E b hbz).symm
    exact Prod.ext hblock (Prod.ext (haz.trans hbz.symm) he)

theorem nextPrefixRow_none_iff {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (N : Fin k → Prop) (S : Finset (RawRow k)) :
    nextPrefixRow ts D N S = none ↔ ∀ j, ¬PrefixBlockReady ts D N S j := by
  constructor
  · intro hn j hj
    obtain ⟨r,hr⟩ := hj
    have hh : (prefixSourceRows ts D N \ prefixDecodedRows ts S).Nonempty := ⟨⟨j,r⟩,hr⟩
    unfold nextPrefixRow nextUndecodedRow at hn
    rw [dite_eq_left hh] at hn
    cases hn
  · intro h
    have hh : ¬(prefixSourceRows ts D N \ prefixDecodedRows ts S).Nonempty := by
      rintro ⟨⟨j,r⟩,hr⟩
      exact h j ⟨r,hr⟩
    unfold nextPrefixRow nextUndecodedRow
    exact dite_eq_right (α := Option (SquareOccurrence (Shapes ts))) hh

/-- Termination decisions agree as well; no word-dependent stopping time
or extra branch-position labels are stored. -/
theorem nextPrefixRow_none_iff_varying_word {k : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (D : Finset (Vertex ts)) (E : Finset (Vertex us))
    (N : Fin k → Prop) (S : Finset (RawRow k)) (I : Finset (Fin k))
    (hknown : ∀ j ∈ I, ts j = us j)
    (hcut : ∀ j, prefixRawCuts ts D j = prefixRawCuts us E j)
    (hunknown : ∀ j ∉ I, N j →
      (.inl 0 : ℕ ⊕ ℕ) ∉ prefixRawCuts ts D j ∧ (j,0) ∉ S) :
    nextPrefixRow ts D N S = none ↔ nextPrefixRow us E N S = none := by
  rw [nextPrefixRow_none_iff,nextPrefixRow_none_iff]
  constructor
  · intro h j hj
    exact h j ((prefixBlockReady_varying_word ts us D E N S I hknown hcut hunknown j).mpr hj)
  · intro h j hj
    exact h j ((prefixBlockReady_varying_word ts us D E N S I hknown hcut hunknown j).mp hj)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_nonfirst_geometry` -/

section

/-!
# The actual non-F source geometry for the prefix-local forest

The canonical per-block BFS and raw incoming boundary data form an actual
forest on the non-F source support.  Shared retained physical nodes keep
its predecessor inside that support.  Partners may lie outside the support
and are handled by the existing two-row atomic step.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem prefix_nonfirst_source_geometry {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    {p : TraceOverlapPattern (Shapes ts)} (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p) :
    ∀ a ∈ prefixSourceRows ts (mateVertexCuts ts W) (fun j => ¬FirstBlockStep p j),
      a ∉ prefixSeedRows ts (mateVertexCuts ts W) →
      ∃ b ∈ prefixSourceRows ts (mateVertexCuts ts W) (fun j => ¬FirstBlockStep p j),
        prefixRank ts (mateVertexCuts ts W) b < prefixRank ts (mateVertexCuts ts W) a ∧
        ∃ c : CircleNode ts, (.inr c : Vertex ts) ∉ mateVertexCuts ts W ∧
          Adjacent ts (.inl b) (.inr c) ∧
          slotNode ts (rowFiberSlot ts a (prefixCanonicalEnter ts (mateVertexCuts ts W) a)) = c := by
  intro a ha hs
  obtain ⟨haNF,haD⟩ := (prefixSourceRows_mem ts (mateVertexCuts ts W)
    (fun j => ¬FirstBlockStep p j) a).mp ha
  obtain ⟨b,hbD,hr,c,hc,hbc,hac⟩ :=
    prefix_canonical_source_geometry ts (mateVertexCuts ts W) a haD hs
  have haa : Adjacent ts (.inl a) (.inr c) := by
    have hadj := slot_endpoints_adjacent ts
      (rowFiberSlot ts a (prefixCanonicalEnter ts (mateVertexCuts ts W) a))
    rw [slotSquare_rowFiberSlot,hac] at hadj
    exact hadj
  have he := shared_retained_node_first_iff ts d h hNo W a b c hc haa hbc
  have hbNF : ¬FirstBlockStep p b.1 := fun hF => haNF (he.mpr hF)
  exact ⟨b,(prefixSourceRows_mem ts (mateVertexCuts ts W)
    (fun j => ¬FirstBlockStep p j) b).mpr ⟨hbNF,hbD⟩,hr,c,hc,hbc,hac⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `prefix_atomic_event` -/

section

/-!
# Actual compact events for the prefix-local source order

The prefix rank prioritizes earlier blocks and otherwise uses only the
current block's literal cut and revealed shape. The actual clean source,
canonical receiver and ordinary-row regularity are derived internally.
Shared cuts, tags, entering mates and event symbols synchronize the whole
atomic state. No supplied transport or chronological-history premise is used.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem prefix_atomic_priority {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (p : TraceOverlapPattern (Shapes ts)) :
    ∀ a ∈ regularNonfirstRows ts D p, ∀ b ∈ regularNonfirstRows ts D p,
      a.1 < b.1 → prefixRank ts D a < prefixRank ts D b := by
  intro a _ b _ hab
  exact prefixRank_lt_of_block_lt ts D a b hab

/-- The inferred clean mode proves actual clean-source membership and the
canonical receiver equality needed for extracting the whole-block payload. -/
theorem prefix_online_clean_source_receiver {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (W : OverlapWickWitness p) (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b)
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some b)
    (e : FourierSlotOccurrence (Shapes ts)) (he : W.mate (rowFiberSlot ts b s) = e)
    (hmode : ChronologicalCleanBlockMode ts p S e.1.1 b.1) :
    e.1.1 ∈ cleanGoodFirstPositions ts p ∧ firstReuseReceiver ts d p h e.1.1 = b.1 := by
  have hprior := next_nonfirst_row_prior_decoded ts D W hD (prefixRank ts D)
    (prefix_atomic_priority ts D p) S b hn
  have hbS := (Finset.mem_sdiff.mp
    (nextUndecodedRow_spec ts (regularNonfirstRows ts D p) (prefixRank ts D) S b hn).1).2
  let i := e.1.1
  let r := e.1.2.1
  let t : RowFiber ts ⟨i,r⟩ := ⟨e.1.2.2,e.2⟩
  have hm : W.mate (rowFiberSlot ts b s) = rowFiberSlot ts ⟨i,r⟩ t := he
  have hlast := (chronological_clean_mode_iff_cleanLast ts d p h W S hS b s hbS
    hprior i r t hm).mp hmode
  have htarget : (W.mate (rowFiberSlot ts b s)).1.1 = i :=
    congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) he
  have hclean := (cleanLastPositions_iff_entering_target_cleanFirst ts d p h W
    (rowFiberSlot ts b s) i htarget).mp hlast
  have hback : W.mate (rowFiberSlot ts ⟨i,r⟩ t) = rowFiberSlot ts b s := by
    have hh := congrArg W.mate hm
    rw [W.mate_involutive] at hh
    exact hh.symm
  have hbackBlock : (W.mate (rowFiberSlot ts ⟨i,r⟩ t)).1.1 = b.1 :=
    congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) hback
  exact ⟨hclean, firstReuseReceiver_eq_of_chronological_entering_mate ts d p h W i b.1
    hmode.1 hmode.2.1 S hS.1 hprior hmode.2.2.1 r t hbackBlock⟩

noncomputable def actualPrefixAtomicEventCode {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p : TraceOverlapPattern (Shapes ts)) (h : overlapMoment d p ≠ 0)
    (hNo : NoAdjacentFR p) (W : OverlapWickWitness p)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (hS : CleanBlockAtomicState ts d p h W S)
    (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b)
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some b)
    (e : FourierSlotOccurrence (Shapes ts)) (he : W.mate (rowFiberSlot ts b s) = e) :
    OrientedCleanEventPayload (Shapes ts e.1.1) (Shapes ts b.1) ⊕
      (Fin 2 × Option (Fin 3)) :=
  if hm : ChronologicalCleanBlockMode ts p S e.1.1 b.1 then
    .inl (actualCleanEventPayload ts d p h W e.1.1 b.1
      (prefix_online_clean_source_receiver ts d p h W D hD S hS b s hn e he hm).1
      (prefix_online_clean_source_receiver ts d p h W D hD S hS b s hn e he hm).2)
  else .inr (mixedRawRowCode ts D hNo W hD b s)

/-- No additional source-regularity certificate is stored in the code: it
follows from the actual selected next row and the shared literal cut. -/
private theorem prefix_event_selected_regular {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (p : TraceOverlapPattern (Shapes ts)) (W : OverlapWickWitness p)
    (hD : mateVertexCuts ts W = D)
    (S : Finset (SquareOccurrence (Shapes ts))) (b : SquareOccurrence (Shapes ts))
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some b) :
    RegularSquare ts p b :=
  regularNonfirstRows_regular_of_cut ts D p W hD b
    (Finset.mem_sdiff.mp
      (nextUndecodedRow_spec ts (regularNonfirstRows ts D p) (prefixRank ts D) S b hn).1).1

/-- Equal actual compact event data synchronize BOTH whole clean blocks or
BOTH ordinary partner rows. The branch is inferred from the actual state;
no clean/unpaired bit or partner-block label is supplied as extra data. -/
theorem actualPrefixAtomicEventCode_step_synchronized {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (d : ℕ)
    (p q : TraceOverlapPattern (Shapes ts)) (hp : overlapMoment d p ≠ 0) (hq : overlapMoment d q ≠ 0)
    (hNo : NoAdjacentFR p) (hNo' : NoAdjacentFR q)
    (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (D : Finset (Vertex ts)) (hD : mateVertexCuts ts W = D) (hD' : mateVertexCuts ts V = D)
    (hF : ∀ i, FirstBlockStep p i ↔ FirstBlockStep q i)
    (hR : ∀ i, LastBlockStep p i ↔ LastBlockStep q i)
    (S : Finset (SquareOccurrence (Shapes ts)))
    (hSp : CleanBlockAtomicState ts d p hp W S) (hSq : CleanBlockAtomicState ts d q hq V S)
    (hS : MatesAgreeOnRows ts W V S) (b : SquareOccurrence (Shapes ts)) (s : RowFiber ts b)
    (hn : nextUndecodedRow ts (regularNonfirstRows ts D p) (prefixRank ts D) S = some b)
    (hn' : nextUndecodedRow ts (regularNonfirstRows ts D q) (prefixRank ts D) S = some b)
    (e : FourierSlotOccurrence (Shapes ts))
    (he : W.mate (rowFiberSlot ts b s) = e) (he' : V.mate (rowFiberSlot ts b s) = e)
    (hcode : actualPrefixAtomicEventCode ts d p hp hNo W D hD S hSp b s hn e he =
      actualPrefixAtomicEventCode ts d q hq hNo' V D hD' S hSq b s hn' e he') :
    chronologicalOnlineAtomicStep ts d p hp W S b s =
        chronologicalOnlineAtomicStep ts d q hq V S b s ∧
      MatesAgreeOnRows ts W V (chronologicalOnlineAtomicStep ts d p hp W S b s) := by
  have hcut : mateVertexCuts ts W = mateVertexCuts ts V := hD.trans hD'.symm
  have hmode := chronologicalCleanBlockMode_iff_of_cut_and_tags ts W V hcut hF hR S e.1.1 b.1
  by_cases hm : ChronologicalCleanBlockMode ts p S e.1.1 b.1
  · have hm' := hmode.mp hm
    have hcompact := hcode
    unfold actualPrefixAtomicEventCode at hcompact
    rw [dite_eq_left hm, dite_eq_left hm'] at hcompact
    have hpayload := Sum.inl.inj hcompact
    have hc := prefix_online_clean_source_receiver ts d p hp W D hD S hSp b s hn e he hm
    have hc' := prefix_online_clean_source_receiver ts d q hq V D hD' S hSq b s hn' e he' hm'
    have htarget : (W.mate (rowFiberSlot ts b s)).1.1 = e.1.1 :=
      congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) he
    have htarget' : (V.mate (rowFiberSlot ts b s)).1.1 = e.1.1 :=
      congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) he'
    have hstep : chronologicalOnlineAtomicStep ts d p hp W S b s =
        S ∪ cleanPairRowSupport ts e.1.1 b.1 := by
      simp only [chronologicalOnlineAtomicStep,htarget,ite_eq_left hm,advanceCleanBlock,hc.2]
    have hstep' : chronologicalOnlineAtomicStep ts d q hq V S b s =
        S ∪ cleanPairRowSupport ts e.1.1 b.1 := by
      simp only [chronologicalOnlineAtomicStep,htarget',ite_eq_left hm',advanceCleanBlock,hc'.2]
    refine ⟨hstep.trans hstep'.symm,?_⟩
    rw [hstep]
    have hboth := actualCleanEventPayload_determines_both_blocks ts d p q hp hq W V
      e.1.1 b.1 hc.1 hc'.1 hc.2 hc'.2 hpayload
    intro a ha t
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hS a ha t
    · rcases (mem_cleanPairRowSupport ts e.1.1 b.1 a).mp ha with ha | ha
      · rcases a with ⟨i,r⟩
        change i = e.1.1 at ha
        subst i
        exact hboth.1 ⟨r,t⟩
      · rcases a with ⟨i,r⟩
        change i = b.1 at ha
        subst i
        exact hboth.2 ⟨r,t⟩
  · have hm' : ¬ChronologicalCleanBlockMode ts q S e.1.1 b.1 :=
      fun hh => hm (hmode.mpr hh)
    have hcompact := hcode
    unfold actualPrefixAtomicEventCode at hcompact
    rw [dite_eq_right hm, dite_eq_right hm'] at hcompact
    have hrow := Sum.inr.inj hcompact
    have hb := prefix_event_selected_regular ts D p W hD S b hn
    have hb' := prefix_event_selected_regular ts D q V hD' S b hn'
    obtain ⟨hpair, hrows⟩ := mixed_pair_step_synchronized ts D hNo hNo' W V hD hD'
      S hS b hb hb' s (he.trans he'.symm) hrow
    have htarget : (W.mate (rowFiberSlot ts b s)).1.1 = e.1.1 :=
      congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) he
    have htarget' : (V.mate (rowFiberSlot ts b s)).1.1 = e.1.1 :=
      congrArg (fun a : FourierSlotOccurrence (Shapes ts) => a.1.1) he'
    have hstep : chronologicalOnlineAtomicStep ts d p hp W S b s = advancePair ts W S b := by
      simp only [chronologicalOnlineAtomicStep, htarget, ite_eq_right hm]
    have hstep' : chronologicalOnlineAtomicStep ts d q hq V S b s = advancePair ts V S b := by
      simp only [chronologicalOnlineAtomicStep, htarget', ite_eq_right hm']
    refine ⟨hstep.trans (hpair.trans hstep'.symm), ?_⟩
    rw [hstep]
    exact hrows

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
