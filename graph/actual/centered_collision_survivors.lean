import graph.minimal
import graph.horizontal.interval_labels

/-!
# Centered collision survivors

This module collects the following parts, each in its own section:

- `collision_marks`: One actual collision mark per surviving residual copy
- `minimal_collision_deficit`: Actual marked-quotient deficit for the literal residual intervals
- `centered_collision_survivors`: Literal partially centered survivors force the actual minimal deficit
-/

/-! ## `collision_marks` -/

section

/-!
# One actual collision mark per surviving residual copy

The marks are chosen from the literal nonfresh label equalities. Their total
support is at most the number of residual copies. The minimal quotient then
has an actual S step in each copy, so all further identifications spend only
the deficit above the required trace order.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

open HorizontalInterval

abbrev LiteralCollisionMark {K : ℕ} (τ : Fin K → BipartiteShape) :=
  (SquareOccurrence τ × SquareOccurrence τ) ⊕ (CircleOccurrence τ × CircleOccurrence τ)

private def squareMarks {K : ℕ} {τ : Fin K → BipartiteShape}
    (a : LiteralCollisionMark τ) : Finset (SquareOccurrence τ × SquareOccurrence τ) :=
  match a with
  | .inl z => {z}
  | .inr _ => ∅

private def circleMarks {K : ℕ} {τ : Fin K → BipartiteShape}
    (a : LiteralCollisionMark τ) : Finset (CircleOccurrence τ × CircleOccurrence τ) :=
  match a with
  | .inl _ => ∅
  | .inr z => {z}

private theorem mark_card {K : ℕ} {τ : Fin K → BipartiteShape}
    (a : LiteralCollisionMark τ) : (squareMarks a).card+(circleMarks a).card=1 := by
  cases a <;> simp [squareMarks,circleMarks]

/-- The actual equality and its literal interval location. The prescribed
source-right/first-tail-left boundary is excluded from circle marks. -/
def LiteralCollisionMark.RealizedIn {K : ℕ} {τ : Fin K → BipartiteShape}
    (a : LiteralCollisionMark τ) (p : TraceOverlapPattern τ) (i n j : Fin K) : Prop :=
  match a with
  | .inl (u,v) => u.1=i ∧ i < v.1 ∧ v.1 ≤ j ∧ p.square.r u v
  | .inr (u,v) => u.1=i ∧ i < v.1 ∧ v.1 ≤ j ∧ p.circle.r u v ∧
      (u.2≠(τ u.1).right ∨ v.1≠n ∨ v.2≠(τ v.1).left)

theorem exists_literal_mark_of_interval_nonfresh {K : ℕ}
    {τ : Fin K → BipartiteShape} {p : TraceOverlapPattern τ} {i n j : Fin K}
    (h : IntervalNonfresh p i n j) :
    ∃ a : LiteralCollisionMark τ, a.RealizedIn p i n j := by
  obtain ⟨r,hir,hrj,hc⟩ := h
  rcases hc with ⟨a,b,he⟩ | ⟨a,b,he,hbad⟩
  · exact ⟨.inl (⟨i,a⟩,⟨r,b⟩),rfl,hir,hrj,he⟩
  · exact ⟨.inr (⟨i,a⟩,⟨r,b⟩),rfl,hir,hrj,he,hbad⟩

/-- No geometry or counting fact is assumed: a collection of actual interval
marks is converted to the original within-copy generator record. -/
noncomputable def marksOfIntervals {K : ℕ} {τ : Fin K → BipartiteShape}
    {p : TraceOverlapPattern τ} {C : Type*} [Fintype C] (copy : Fin K → C)
    (i n j : C → Fin K) (mark : C → LiteralCollisionMark τ)
    (hmark : ∀ c, (mark c).RealizedIn p (i c) (n c) (j c))
    (hcopy : ∀ c r, i c ≤ r → r ≤ j c → copy r=c) :
    WithinCopyCollisionMarks τ copy where
  square := Finset.univ.biUnion (fun c => squareMarks (mark c))
  circle := Finset.univ.biUnion (fun c => circleMarks (mark c))
  square_copy := by
    intro z hz
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hz
    have hh := hmark c
    cases hm : mark c with
    | inl uv =>
      simp only [hm,squareMarks,Finset.mem_singleton] at hc
      subst z
      simp only [hm,LiteralCollisionMark.RealizedIn] at hh
      exact (hcopy c uv.1.1 (by rw [hh.1]) (by rw [hh.1]; exact hh.2.1.le.trans hh.2.2.1)).trans
        (hcopy c uv.2.1 hh.2.1.le hh.2.2.1).symm
    | inr uv => simp [hm,squareMarks] at hc
  circle_copy := by
    intro z hz
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hz
    have hh := hmark c
    cases hm : mark c with
    | inl uv => simp [hm,circleMarks] at hc
    | inr uv =>
      simp only [hm,circleMarks,Finset.mem_singleton] at hc
      subst z
      simp only [hm,LiteralCollisionMark.RealizedIn] at hh
      exact (hcopy c uv.1.1 (by rw [hh.1]) (by rw [hh.1]; exact hh.2.1.le.trans hh.2.2.1)).trans
        (hcopy c uv.2.1 hh.2.1.le hh.2.2.1).symm
  square_blocks_ne := by
    intro z hz
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hz
    have hh := hmark c
    cases hm : mark c with
    | inl uv =>
      simp only [hm,squareMarks,Finset.mem_singleton] at hc
      subst z
      simp only [hm,LiteralCollisionMark.RealizedIn] at hh
      rw [hh.1]
      exact ne_of_lt hh.2.1
    | inr uv => simp [hm,squareMarks] at hc
  circle_blocks_ne := by
    intro z hz
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hz
    have hh := hmark c
    cases hm : mark c with
    | inl uv => simp [hm,circleMarks] at hc
    | inr uv =>
      simp only [hm,circleMarks,Finset.mem_singleton] at hc
      subst z
      simp only [hm,LiteralCollisionMark.RealizedIn] at hh
      rw [hh.1]
      exact ne_of_lt hh.2.1

variable {K : ℕ} {τ : Fin K → BipartiteShape} {p : TraceOverlapPattern τ}
  {C : Type*} [Fintype C] {copy : Fin K → C} {i n j : C → Fin K}
  {mark : C → LiteralCollisionMark τ}
  {hmark : ∀ c, (mark c).RealizedIn p (i c) (n c) (j c)}
  {hcopy : ∀ c r, i c ≤ r → r ≤ j c → copy r=c}

theorem marksOfIntervals_realized : (marksOfIntervals copy i n j mark hmark hcopy).Realized p := by
  constructor
  · intro z hz
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hz
    have hh := hmark c
    cases hm : mark c with
    | inl uv =>
      simp only [hm,squareMarks,Finset.mem_singleton] at hc
      subst z
      simp only [hm,LiteralCollisionMark.RealizedIn] at hh
      exact hh.2.2.2
    | inr uv => simp [hm,squareMarks] at hc
  · intro z hz
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hz
    have hh := hmark c
    cases hm : mark c with
    | inl uv => simp [hm,circleMarks] at hc
    | inr uv =>
      simp only [hm,circleMarks,Finset.mem_singleton] at hc
      subst z
      simp only [hm,LiteralCollisionMark.RealizedIn] at hh
      exact hh.2.2.2.1

theorem marksOfIntervals_card_le :
    (marksOfIntervals copy i n j mark hmark hcopy).square.card+
      (marksOfIntervals copy i n j mark hmark hcopy).circle.card ≤ Fintype.card C := by
  have hs := Finset.card_biUnion_le (s := Finset.univ) (t := fun c => squareMarks (mark c))
  have hc := Finset.card_biUnion_le (s := Finset.univ) (t := fun c => circleMarks (mark c))
  calc
    _ ≤ (∑ c, (squareMarks (mark c)).card)+(∑ c, (circleMarks (mark c)).card) :=
      Nat.add_le_add hs hc
    _ = ∑ c : C, ((squareMarks (mark c)).card+(circleMarks (mark c)).card) :=
      (Finset.sum_add_distrib).symm
    _ = Fintype.card C := by simp only [mark_card,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]

theorem marksOfIntervals_marks_interval (c : C) :
    (marksOfIntervals copy i n j mark hmark hcopy).MarksInterval (i c) (n c) (j c) := by
  have hh := hmark c
  cases hm : mark c with
  | inl uv =>
    simp only [hm,LiteralCollisionMark.RealizedIn] at hh
    rcases uv with ⟨⟨u,a⟩,⟨v,b⟩⟩
    dsimp only at hh
    obtain ⟨rfl,huv,hvj,_⟩ := hh
    refine ⟨v,huv,hvj,Or.inl ⟨a,b,?_⟩⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨c,Finset.mem_univ _,by simp [hm,squareMarks]⟩
  | inr uv =>
    simp only [hm,LiteralCollisionMark.RealizedIn] at hh
    rcases uv with ⟨⟨u,a⟩,⟨v,b⟩⟩
    dsimp only at hh
    obtain ⟨rfl,huv,hvj,_,hbad⟩ := hh
    refine ⟨v,huv,hvj,Or.inr ⟨a,b,?_,hbad⟩⟩
    apply Finset.mem_biUnion.mpr
    exact ⟨c,Finset.mem_univ _,by simp [hm,circleMarks]⟩

/-- One actual realized mark per literal nonfresh interval, including the
terminal two-factor interval. All injective-tail geometry comes from labels. -/
theorem exists_sparse_marks_of_actual_intervals {K d m : ℕ}
    (ts : Fin K → Quantitative.DerivationTree)
    (l : TraceOccurrenceLabeling (fun t => (Cactus.encode (ts t)).toShape) d m)
    {C : Type*} [Fintype C] (copy : Fin K → C) (start len : C → ℕ)
    (hend : ∀ c, start c+len c+1 < K)
    (L : ∀ c, IntervalLabeling ts l (start c) (len c) (hend c))
    (hcopy : ∀ c r, sourceBlock (start c) (len c) (hend c) ≤ r →
      r ≤ lastBlock (start c) (len c) (hend c) → copy r=c)
    (hnonfresh : ∀ c, ¬(L c).labels.Fresh) :
    ∃ M : WithinCopyCollisionMarks (fun t => (Cactus.encode (ts t)).toShape) copy,
      M.Realized l.pattern ∧ M.square.card+M.circle.card ≤ Fintype.card C ∧
      ∀ c, M.MarksInterval (sourceBlock (start c) (len c) (hend c))
        (firstBlock (start c) (len c) (hend c)) (lastBlock (start c) (len c) (hend c)) := by
  have hex (c : C) := exists_literal_mark_of_interval_nonfresh
    ((L c).nonfresh_iff.mp (hnonfresh c))
  choose mark hmark using hex
  exact ⟨marksOfIntervals copy _ _ _ mark hmark hcopy,marksOfIntervals_realized,
    marksOfIntervals_card_le,marksOfIntervals_marks_interval⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

end

/-! ## `minimal_collision_deficit` -/

section

/-!
# Actual marked-quotient deficit for the literal residual intervals

Each nonfresh residual copy contributes one chosen literal mark. Its genuine
nonbacktracking or externally paired centered support forces an S step on the
minimal quotient itself. The exact further class loss is therefore bounded
by the original deficit minus the trace order.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

open HorizontalInterval

/-- All geometric hypotheses of the minimal collision gap are obtained from
the actual injective interval labels. At most `2*q` literal marks are used. -/
theorem actual_intervals_minimal_deficit {K d m q : ℕ}
    (ts : Fin K → Quantitative.DerivationTree) (hd : 0 < d)
    (l : TraceOccurrenceLabeling (fun t => (Cactus.encode (ts t)).toShape) d m)
    (W : OverlapWickWitness l.pattern) (copy : Fin K → Fin (2*q))
    (start len : Fin (2*q) → ℕ) (hend : ∀ c, start c+len c+1 < K)
    (L : ∀ c, IntervalLabeling ts l (start c) (len c) (hend c))
    (hcopy : ∀ c r, sourceBlock (start c) (len c) (hend c) ≤ r →
      r ≤ lastBlock (start c) (len c) (hend c) → copy r=c)
    (hnonfresh : ∀ c, ¬(L c).labels.Fresh)
    (hsupported : ∀ c, ¬(L c).labels.BacktracksHead ∨
      ∃ a : FourierSlotOccurrence (fun t => (Cactus.encode (ts t)).toShape),
        (a.1.1=sourceBlock (start c) (len c) (hend c) ∨
          a.1.1=firstBlock (start c) (len c) (hend c)) ∧
        (W.mate a).1.1≠sourceBlock (start c) (len c) (hend c) ∧
        (W.mate a).1.1≠firstBlock (start c) (len c) (hend c)) :
    ∃ M : WithinCopyCollisionMarks (fun t => (Cactus.encode (ts t)).toShape) copy,
      ∃ hM : M.Realized l.pattern,
        M.square.card+M.circle.card ≤ 2*q ∧
        (∀ c : Fin (2*q), ∃ s : Fin K, copy s=c ∧ MiddleBlockStep (pattern W M hM) s) ∧
        (q : ℤ) ≤ dimensionDeficit ts (pattern W M hM) ∧
        (weightedClassLoss (pattern W M hM) l.pattern : ℤ) ≤ dimensionDeficit ts l.pattern-q := by
  obtain ⟨M,hM,hcard,hmark⟩ := exists_sparse_marks_of_actual_intervals
    ts l copy start len hend L hcopy hnonfresh
  have hgap (c : Fin (2*q)) : ∃ s : Fin K, copy s=c ∧ MiddleBlockStep (pattern W M hM) s := by
    have hsupp : ¬QuotientReversedIso ts l.pattern
        (sourceBlock (start c) (len c) (hend c)) (firstBlock (start c) (len c) (hend c)) ∨
        ∃ a : FourierSlotOccurrence (fun t => (Cactus.encode (ts t)).toShape),
          (a.1.1=sourceBlock (start c) (len c) (hend c) ∨
            a.1.1=firstBlock (start c) (len c) (hend c)) ∧
          (W.mate a).1.1≠sourceBlock (start c) (len c) (hend c) ∧
          (W.mate a).1.1≠firstBlock (start c) (len c) (hend c) := by
      rcases hsupported c with hno | hex
      · exact Or.inl (fun he => hno ((L c).backtracksHead_iff.mpr he))
      · exact Or.inr hex
    obtain ⟨s,his,hsj,hS⟩ := minimal_marked_interval_has_S ts hd W M hM
      (sourceBlock (start c) (len c) (hend c))
      (firstBlock (start c) (len c) (hend c)) (lastBlock (start c) (len c) (hend c))
      rfl (tail_le_last (start c) (len c) (hend c) 0)
      (L c).tail_square_disjoint (L c).tail_incoming_unique (hmark c) hsupp
    exact ⟨s,hcopy c s his hsj,hS⟩
  have h0 := overlapMoment_ne_zero_of_witness ts hd (pattern W M hM) (witness W M hM)
  have hdef := traceOrder_le_dimensionDeficit_of_copy_S_steps ts d (pattern W M hM) h0 copy hgap
  refine ⟨M,hM,by simpa only [Fintype.card_fin] using hcard,hgap,hdef,?_⟩
  have hloss := dimensionDeficit_sub_pattern ts W M hM
  omega

end EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

end

/-! ## `centered_collision_survivors` -/

section

/-!
# Literal partially centered survivors force the actual minimal deficit

The externally paired alternative is derived from the actual surviving
partially centered Wick groups. No crossing slot or minimum deficit is
supplied as a hypothesis.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.HorizontalJoin

open BipartiteShape FramedShape

theorem PairLabeling.backtracksHead_not_fresh {n d m : ℕ} {σ : FramedShape}
    {τ : Fin (n+1) → FramedShape} (L : PairLabeling σ (chain (List.ofFn τ)) d m)
    (hσ : 0 < σ.toShape.squares) (hB : L.BacktracksHead) : ¬L.Fresh := by
  obtain ⟨e,hes,_⟩ := hB
  let a : Fin σ.toShape.squares := ⟨0,hσ⟩
  exact L.not_fresh_iff_chainNonfresh.mpr (Or.inl ⟨0,a,e.square a,hes a⟩)

end EllipsoidFitting.Graph.HorizontalJoin

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

open HorizontalInterval

/-- Every residual interval is either an actual nonbacktracking collision or
an actual matched pair in a marked centering group. Disjointness from the
isolated groups is exactly the surviving-Wick condition. -/
theorem actual_centered_survivors_minimal_deficit {K d m q : ℕ}
    (ts : Fin K → Quantitative.DerivationTree) (hd : 0 < d)
    (l : TraceOccurrenceLabeling (fun t => (Cactus.encode (ts t)).toShape) d m)
    (W : OverlapWickWitness l.pattern) (copy : Fin K → Fin (2*q))
    (start len : Fin (2*q) → ℕ) (hend : ∀ c, start c+len c+1 < K)
    (L : ∀ c, IntervalLabeling ts l (start c) (len c) (hend c))
    (hcopy : ∀ c r, sourceBlock (start c) (len c) (hend c) ≤ r →
      r ≤ lastBlock (start c) (len c) (hend c) → copy r=c)
    {G : Type*} [Fintype G] (group : Fin K → G) (marked : Finset G)
    (hsurvives : Disjoint marked (wickIsolatedCopies group W))
    (hsector : ∀ c, (¬(L c).labels.Fresh ∧ ¬(L c).labels.BacktracksHead) ∨
      ((L c).labels.BacktracksHead ∧ ∃ g ∈ marked, ∀ t, group t=g ↔
        t=sourceBlock (start c) (len c) (hend c) ∨ t=firstBlock (start c) (len c) (hend c))) :
    ∃ M : WithinCopyCollisionMarks (fun t => (Cactus.encode (ts t)).toShape) copy,
      ∃ hM : M.Realized l.pattern,
        M.square.card+M.circle.card ≤ 2*q ∧
        (∀ c : Fin (2*q), ∃ s : Fin K, copy s=c ∧ MiddleBlockStep (pattern W M hM) s) ∧
        (q : ℤ) ≤ dimensionDeficit ts (pattern W M hM) ∧
        (weightedClassLoss (pattern W M hM) l.pattern : ℤ) ≤ dimensionDeficit ts l.pattern-q := by
  apply actual_intervals_minimal_deficit ts hd l W copy start len hend L hcopy
  · intro c
    rcases hsector c with ⟨hn,_⟩ | ⟨hB,_⟩
    · exact hn
    · apply (L c).labels.backtracksHead_not_fresh _ hB
      simpa only [FramedShape.toShape_squares,Cactus.encode_squares] using
        (ts (sourceBlock (start c) (len c) (hend c))).cost_pos
  · intro c
    rcases hsector c with ⟨_,hno⟩ | ⟨_,g,hg,hgroup⟩
    · exact Or.inl hno
    · exact Or.inr (marked_pair_survivor_crosses_pair W group marked hsurvives g hg
        (sourceBlock (start c) (len c) (hend c)) (firstBlock (start c) (len c) (hend c)) hgroup)

end EllipsoidFitting.Graph.OriginalEstimatesProof.MinimalMarkedWick

end
