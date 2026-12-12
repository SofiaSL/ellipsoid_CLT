import graph.oriented.sector_eventual_mass
import graph.oriented.literal_mark_alphabet
import graph.native_mirrored_literal_mark
import graph.walk_bridge_single_excursion
import graph.reference.oriented_marked_aggregation
import graph.oriented.supported_word_equiv

/-!
# Oriented

This module collects the following parts, each in its own section:

- `oriented_interval_survivors`: Native endpoint marks and generated quotient support in actual copies
- `oriented_surviving_support`: Actual surviving groups supply all oriented marked-count support
-/

/-! ## `oriented_interval_survivors` -/

section

/-! # Native endpoint marks and generated quotient support in actual copies -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualOrientedIntervals
open Quantitative MinimalMarkedWick HorizontalInterval TraceReflection SegmentedTailTags

variable {c n K d m : ℕ}

noncomputable def nativeMark (ts : Fin K → DerivationTree) (flip : Bool)
    (a : LiteralCollisionMark (CorePhysical.Shapes (trees ts flip))) : LiteralCollisionMark (CorePhysical.Shapes ts) := by
  cases flip
  · exact a
  · exact literalMarkEquiv ts a

def LiteralCollisionMark.Related {k : ℕ} {τ : Fin k → BipartiteShape}
    (a : LiteralCollisionMark τ) (p : TraceOverlapPattern τ) : Prop :=
  match a with
  | .inl z => p.square.r z.1 z.2
  | .inr z => p.circle.r z.1 z.2

/-- Native literal coordinates, including the actual endpoint orientation. -/
theorem nativeMark_located {c n : ℕ} (ts : Fin (c*(n+2)) → DerivationTree)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) (i : Fin c) (flip : Bool)
    (a : LiteralCollisionMark (CorePhysical.Shapes (trees ts flip)))
    (ha : a.RealizedIn ((labels ts l flip).pattern)
      (sourceBlock (copyStart i flip) n (copyEnd i flip))
      (firstBlock (copyStart i flip) n (copyEnd i flip))
      (lastBlock (copyStart i flip) n (copyEnd i flip))) :
    (nativeMark ts flip a).EndpointLocated (RectangularCollision.lo i) (RectangularCollision.hi i) flip := by
  cases flip
  · change a.EndpointLocated _ _ false
    have hl := RectangularCollision.source_eq_lo (n := n) i
    have hh := RectangularCollision.last_eq_hi (n := n) i
    cases a with
    | inl z => exact ⟨ha.1.trans hl,by simpa only [EndpointTarget,Bool.false_eq_true,ite_false,← hl,← hh] using ⟨ha.2.1,ha.2.2.1⟩⟩
    | inr z => exact ⟨ha.1.trans hl,by simpa only [EndpointTarget,Bool.false_eq_true,ite_false,← hl,← hh] using ⟨ha.2.1,ha.2.2.1⟩⟩
  · change (literalMarkEquiv ts a).EndpointLocated (RectangularCollision.lo i) (RectangularCollision.hi i) true
    have ha' := literalMarkEquiv_realizedAtRight ts l.pattern _ _ _ a ha
    have hl := RectangularCollision.last_mirror_eq_lo (n := n) i
    have hh := RectangularCollision.source_mirror_eq_hi (n := n) i
    cases hmark : literalMarkEquiv ts a with
    | inl z =>
      rw [hmark] at ha'
      exact ⟨ha'.1.trans hh,by simpa only [EndpointTarget,ite_true,← hl,← hh] using ⟨ha'.2.1,ha'.2.2.1⟩⟩
    | inr z =>
      rw [hmark] at ha'
      exact ⟨ha'.1.trans hh,by simpa only [EndpointTarget,ite_true,← hl,← hh] using ⟨ha'.2.1,ha'.2.2.1⟩⟩

theorem nativeMark_related (ts : Fin K → DerivationTree)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) (flip : Bool)
    (i near j : Fin K) (a : LiteralCollisionMark (CorePhysical.Shapes (trees ts flip)))
    (ha : a.RealizedIn (labels ts l flip).pattern i near j) :
    LiteralCollisionMark.Related (nativeMark ts flip a) l.pattern := by
  cases flip <;> cases a with
  | inl z => exact ha.2.2.2
  | inr z => exact ha.2.2.2.1

/-- One actually stored native pair supplies a minimal S step in its own
copy, for either endpoint orientation and the same genuine Wick mates. -/
theorem minimal_gap_of_native_mark {c n : ℕ}
    (ts : Fin (c*(n+2)) → DerivationTree) (hd : 0 < d)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) (W : OverlapWickWitness l.pattern)
    (i : Fin c) (flip : Bool)
    (L : IntervalLabeling (trees ts flip) (labels ts l flip) (copyStart i flip) n (copyEnd i flip))
    (a : LiteralCollisionMark (CorePhysical.Shapes (trees ts flip)))
    (ha : a.RealizedIn (labels ts l flip).pattern
      (sourceBlock (copyStart i flip) n (copyEnd i flip))
      (firstBlock (copyStart i flip) n (copyEnd i flip))
      (lastBlock (copyStart i flip) n (copyEnd i flip)))
    (M : WithinCopyCollisionMarks (CorePhysical.Shapes ts) (RectangularCollision.copy (n := n)))
    (hM : M.Realized l.pattern) (hmem : M.ContainsLiteral (nativeMark ts flip a))
    (hsupported : ¬L.labels.BacktracksHead ∨
      ∃ x : FourierSlotOccurrence (CorePhysical.Shapes ts),
        (x.1.1=nativeBlock flip (sourceBlock (copyStart i flip) n (copyEnd i flip)) ∨
          x.1.1=nativeBlock flip (firstBlock (copyStart i flip) n (copyEnd i flip))) ∧
        (W.mate x).1.1 ≠ nativeBlock flip (sourceBlock (copyStart i flip) n (copyEnd i flip)) ∧
        (W.mate x).1.1 ≠ nativeBlock flip (firstBlock (copyStart i flip) n (copyEnd i flip))) :
    ∃ s : Fin (c*(n+2)),RectangularCollision.copy s=i ∧
      MiddleBlockStep (pattern W M hM) s := by
  cases flip
  · have hmarks := M.marksInterval_of_containsLiteral a _ _ _ ha hmem
    have hsupp : ¬QuotientReversedIso ts l.pattern
        (sourceBlock (copyStart i false) n (copyEnd i false))
        (firstBlock (copyStart i false) n (copyEnd i false)) ∨
        ∃ x : FourierSlotOccurrence (CorePhysical.Shapes ts),
          (x.1.1=sourceBlock (copyStart i false) n (copyEnd i false) ∨
            x.1.1=firstBlock (copyStart i false) n (copyEnd i false)) ∧
          (W.mate x).1.1 ≠ sourceBlock (copyStart i false) n (copyEnd i false) ∧
          (W.mate x).1.1 ≠ firstBlock (copyStart i false) n (copyEnd i false) := by
      rcases hsupported with h | h
      · exact Or.inl (fun he => h (L.backtracksHead_iff.mpr he))
      · exact Or.inr h
    obtain ⟨s,hs,he,hS⟩ := minimal_marked_interval_has_S ts hd W M hM
      (sourceBlock (copyStart i false) n (copyEnd i false))
      (firstBlock (copyStart i false) n (copyEnd i false))
      (lastBlock (copyStart i false) n (copyEnd i false)) rfl (tail_le_last _ _ _ 0)
      L.tail_square_disjoint L.tail_incoming_unique hmarks hsupp
    refine ⟨s,RectangularCollision.copy_of_between i s ?_ ?_,hS⟩
    · simpa only [copyStart,Bool.false_eq_true,ite_false,RectangularCollision.source_eq_lo] using hs
    · simpa only [copyStart,Bool.false_eq_true,ite_false,RectangularCollision.last_eq_hi] using he
  · have hmem' : NativeMarkMem ts M a := by cases a <;> exact hmem
    obtain ⟨s,hs,he,hS⟩ := minimal_marked_mirrored_interval_has_S ts hd l W M hM
      (copyStart i true) n (copyEnd i true) L a ha hmem' hsupported
    refine ⟨s,RectangularCollision.copy_of_between i s ?_ ?_,hS⟩
    · simpa only [copyStart,ite_true,RectangularCollision.last_mirror_eq_lo] using hs
    · simpa only [copyStart,ite_true,RectangularCollision.source_mirror_eq_hi] using he

/-- The native chronological quotient tail uses the polynomial threshold
alphabet. In particular, no chronological tag is permuted across copies. -/
theorem refined_copy_tail_word_mem {c n d' : ℕ}
    (ts : Fin (c*(n+2)) → DerivationTree)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) (i : Fin c) (flip : Bool)
    (L : IntervalLabeling (trees ts flip) (labels ts l flip) (copyStart i flip) n (copyEnd i flip))
    (p : TraceOverlapPattern (CorePhysical.Shapes ts)) (hp : overlapMoment d' p ≠ 0)
    (href : ∀ a b,p.square.r a b → l.pattern.square.r a b) :
    (fun t : Fin (n+1) => blockFRWord p (finProdFinEquiv (i,tailPosition flip t))) ∈
      thresholdFRWords (orientedCopyTailPositions (fun _ : Fin c => flip)
        (Finset.univ.filter (MiddleBlockStep p)) i) := by
  cases flip
  · have h := L.refined_tail_word_mem_segmented_thresholds p hp href
    simp only [copyStart,Bool.false_eq_true,ite_false,tailPosition,
      RectangularCollision.tail_eq,patternTailMiddlePositions,orientedCopyTailPositions,
      Finset.mem_filter,Finset.mem_univ,true_and,blockFRWord] at h ⊢
    convert h using 1 <;> first
    | rfl
    | (funext t;exact Prod.ext (decide_eq_decide.mpr Iff.rfl) (decide_eq_decide.mpr Iff.rfl))
    | (congr 1;ext t;simp only [Finset.mem_filter,Finset.mem_univ,true_and])
  · have h := L.mirrored_refined_tail_word_mem_thresholds p hp href
    simpa only [copyStart,ite_true,tailPosition,RectangularCollision.mirrored_tail_eq,
      orientedCopyTailPositions,Finset.mem_filter,Finset.mem_univ,true_and,blockFRWord] using h

noncomputable def rectangularEndpointMarkFamily {c n B Dv : ℕ}
    (flip : Fin c → Bool) (code : Fin c → LiteralIntervalMarkCode B Dv)
    (ts : Fin (c*(n+2)) → DerivationTree) :
    WithinCopyCollisionMarks (CorePhysical.Shapes ts) (RectangularCollision.copy (n := n)) :=
  endpointCodeMarks (CorePhysical.Shapes ts) RectangularCollision.copy RectangularCollision.lo RectangularCollision.hi
    flip RectangularCollision.lo_le_hi RectangularCollision.copy_of_between code

/-- The actual finite labels and actual surviving Wick mate support choose
one universal native code, with S support and the literal chronological
word of its genuine generated quotient. -/
theorem exists_actual_oriented_code_minimal_support {c n Dv : ℕ}
    (ts : Fin (c*(n+2)) → DerivationTree) (hd : 0 < d)
    (l : TraceOccurrenceLabeling (CorePhysical.Shapes ts) d m) (W : OverlapWickWitness l.pattern)
    (flip : Fin c → Bool)
    (L : ∀ i,IntervalLabeling (trees ts (flip i)) (labels ts l (flip i))
      (copyStart i (flip i)) n (copyEnd i (flip i)))
    (hnonfresh : ∀ i,¬(L i).labels.Fresh)
    (hsupported : ∀ i,¬(L i).labels.BacktracksHead ∨
      ∃ x : FourierSlotOccurrence (CorePhysical.Shapes ts),
        (x.1.1=nativeBlock (flip i) (sourceBlock (copyStart i (flip i)) n (copyEnd i (flip i))) ∨
          x.1.1=nativeBlock (flip i) (firstBlock (copyStart i (flip i)) n (copyEnd i (flip i)))) ∧
        (W.mate x).1.1 ≠ nativeBlock (flip i) (sourceBlock (copyStart i (flip i)) n (copyEnd i (flip i))) ∧
        (W.mate x).1.1 ≠ nativeBlock (flip i) (firstBlock (copyStart i (flip i)) n (copyEnd i (flip i))))
    (hrow : ∀ t,(CorePhysical.Shapes ts t).squares ≤ Dv) (hcircle : ∀ t,(CorePhysical.Shapes ts t).circles ≤ Dv) :
    ∃ code : Fin c → LiteralIntervalMarkCode (n+1) Dv,
      ∃ hM : (rectangularEndpointMarkFamily flip code ts).Realized l.pattern,
        (∀ i,∃ s,RectangularCollision.copy s=i ∧
          MiddleBlockStep (pattern W (rectangularEndpointMarkFamily flip code ts) hM) s) ∧
        blockFRWord (pattern W (rectangularEndpointMarkFamily flip code ts) hM) ∈
          orientedGlobalThresholdWords flip (orientedCopyTailPositions flip (Finset.univ.filter
            (MiddleBlockStep (pattern W (rectangularEndpointMarkFamily flip code ts) hM)))) := by
  have hex (i : Fin c) := exists_literal_mark_of_interval_nonfresh
    ((L i).nonfresh_iff.mp (hnonfresh i))
  choose mark hmark using hex
  let a : Fin c → LiteralCollisionMark (CorePhysical.Shapes ts) := fun i => nativeMark ts (flip i) (mark i)
  have haloc (i : Fin c) : (a i).EndpointLocated (RectangularCollision.lo i) (RectangularCollision.hi i) (flip i) :=
    nativeMark_located ts l i (flip i) (mark i) (hmark i)
  obtain ⟨code,hs,hc⟩ := exists_endpointCodeMarks_with_literal_membership
    RectangularCollision.copy RectangularCollision.lo RectangularCollision.hi flip
    RectangularCollision.lo_le_hi RectangularCollision.copy_of_between a haloc
    RectangularCollision.hi_width hrow hcircle
  let M := rectangularEndpointMarkFamily flip code ts
  have hM : M.Realized l.pattern := by
    constructor
    · intro z hz
      obtain ⟨i,hi⟩ := (hs z).mp hz
      have hrel := nativeMark_related ts l (flip i) _ _ _ (mark i) (hmark i)
      change LiteralCollisionMark.Related (a i) l.pattern at hrel
      rw [hi] at hrel
      exact hrel
    · intro z hz
      obtain ⟨i,hi⟩ := (hc z).mp hz
      have hrel := nativeMark_related ts l (flip i) _ _ _ (mark i) (hmark i)
      change LiteralCollisionMark.Related (a i) l.pattern at hrel
      rw [hi] at hrel
      exact hrel
  have hmem (i : Fin c) : M.ContainsLiteral (a i) := by
    cases hi : a i with
    | inl z => exact (hs z).mpr ⟨i,hi⟩
    | inr z => exact (hc z).mpr ⟨i,hi⟩
  refine ⟨code,hM,?_,?_⟩
  · intro i
    exact minimal_gap_of_native_mark ts hd l W i (flip i) (L i) (mark i) (hmark i)
      M hM (hmem i) (hsupported i)
  · let p0 := pattern W M hM
    have hp0 : overlapMoment d p0 ≠ 0 := overlapMoment_ne_zero_of_witness ts hd p0 (MinimalMarkedWick.witness W M hM)
    have href := (pattern_le_original W M hM).1
    apply word_mem_orientedGlobalThresholdWords
    intro i
    have ht := refined_copy_tail_word_mem ts l i (flip i) (L i) p0 hp0 (fun _ _ h => href h)
    simpa only [orientedCopyTailPositions] using ht

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualOrientedIntervals

end

/-! ## `oriented_surviving_support` -/

section

/-! # Actual surviving groups supply all oriented marked-count support -/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.ActualOrientedIntervals
open Quantitative MinimalMarkedWick HorizontalInterval TraceReflection SegmentedTailTags CorePhysical
open _root_.EllipsoidFitting.Graph.HorizontalJoin

variable {c n d m : ℕ}

theorem native_source_position (i : Fin c) (flip : Bool) :
    nativeBlock flip (sourceBlock (copyStart (n := n) i flip) n (copyEnd i flip))=
      finProdFinEquiv (i,orientedPairPosition flip 0) := by
  cases flip
  · exact RectangularCollision.source_eq_lo i
  · simpa only [nativeBlock,copyStart,orientedPairPosition,ite_true,Fin.rev_zero,RectangularCollision.hi]
      using RectangularCollision.source_mirror_eq_hi (n := n) i

theorem native_first_position (i : Fin c) (flip : Bool) :
    nativeBlock flip (firstBlock (copyStart (n := n) i flip) n (copyEnd i flip))=
      finProdFinEquiv (i,orientedPairPosition flip 1) := by
  cases flip
  · simpa only [nativeBlock,firstBlock,copyStart,orientedPairPosition,Bool.false_eq_true,
      ite_false,Fin.succ_zero_eq_one] using RectangularCollision.tail_eq (n := n) i 0
  · apply Fin.ext
    change c*(n+2)-(i.rev.val*(n+2)+1+0+1)=((1 : Fin (n+2)).rev).val+(n+2)*i.val
    have h := congrArg Fin.val (RectangularCollision.source_mirror_eq_hi (n := n) i)
    change c*(n+2)-(i.rev.val*(n+2)+1)=n+1+(n+2)*i.val at h
    have hv : ((1 : Fin (n+2)).rev).val=n := by
      rw [Fin.val_rev]
      have h1 : (1 : Fin (n+2)).val=1 := rfl
      rw [h1]
      omega
    rw [hv]
    omega

/-- Every actual random-sector term that survives partial centering is in
one fixed finite marked family, with the generated quotient's true word.
Nonfreshness and external mates are proved here from the two sector cases. -/
theorem exists_actual_surviving_oriented_code {c n Dv : ℕ}
    (ts : Fin (c*(n+2)) → DerivationTree) (hd : 0 < d)
    (l : TraceOccurrenceLabeling (Shapes ts) d m) (W : OverlapWickWitness l.pattern)
    (centered flip : Fin c → Bool)
    (L : ∀ i,IntervalLabeling (trees ts (flip i)) (labels ts l (flip i))
      (copyStart i (flip i)) n (copyEnd i (flip i)))
    (hsector : ∀ i,if centered i then (L i).labels.BacktracksHead else
      ¬(L i).labels.Fresh ∧ ¬(L i).labels.BacktracksHead)
    (hsurvives : Disjoint (uniformBlockMarks (fun i => if centered i then {none} else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) W))
    (hrow : ∀ t,(Shapes ts t).squares ≤ Dv) (hcircle : ∀ t,(Shapes ts t).circles ≤ Dv) :
    ∃ code : Fin c → LiteralIntervalMarkCode (n+1) Dv,
      ∃ hM : (rectangularEndpointMarkFamily flip code ts).Realized l.pattern,
        (∀ i,∃ s,RectangularCollision.copy s=i ∧
          MiddleBlockStep (pattern W (rectangularEndpointMarkFamily flip code ts) hM) s) ∧
        blockFRWord (pattern W (rectangularEndpointMarkFamily flip code ts) hM) ∈
          orientedGlobalThresholdWords flip (orientedCopyTailPositions flip (Finset.univ.filter
            (MiddleBlockStep (pattern W (rectangularEndpointMarkFamily flip code ts) hM)))) := by
  apply exists_actual_oriented_code_minimal_support ts hd l W flip L
  · intro i
    have h := hsector i
    cases hc : centered i
    · simp only [hc,Bool.false_eq_true,ite_false] at h
      exact h.1
    · simp only [hc,ite_true] at h
      apply (L i).labels.backtracksHead_not_fresh _ h
      simpa only [FramedShape.toShape_squares,Cactus.encode_squares] using
        (trees ts (flip i) (sourceBlock (copyStart i (flip i)) n (copyEnd i (flip i)))).cost_pos
  · intro i
    have h := hsector i
    cases hc : centered i
    · simp only [hc,Bool.false_eq_true,ite_false] at h
      exact Or.inl h.2
    · simp only [hc,ite_true] at h
      right
      simpa only [native_source_position,native_first_position] using
        oriented_centered_pair_crossing_slot W centered flip hsurvives i hc
  · exact hrow
  · exact hcircle

private theorem actual_oriented_reference_survivor_property_core {q n Dv δ : ℕ}
    (f : DerivationTree →₀ ℝ) (hd : 0 < d)
    (word : Fin (2*q*(n+2)) → f.support)
    (p : TraceOverlapPattern (CorePhysical.Shapes (fun i => (word i).val)))
    (W : OverlapWickWitness p)
    (l : TraceOccurrenceLabeling (Shapes (fun i => (word i).val)) d m)
    (hl : l.pattern=p) (centered flip : Fin (2*q) → Bool)
    (L : ∀ i,IntervalLabeling (trees (fun j => (word j).val) (flip i))
      (labels (fun j => (word j).val) l (flip i))
      (copyStart i (flip i)) n (copyEnd i (flip i)))
    (hsector : ∀ i,if centered i then (L i).labels.BacktracksHead else
      ¬(L i).labels.Fresh ∧ ¬(L i).labels.BacktracksHead)
    (hsurvives : Disjoint (uniformBlockMarks (fun i => if centered i then {none} else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) W))
    (hδ : dimensionDeficit (fun i => (word i).val) p=(δ : ℤ))
    (hrow : ∀ t,(Shapes (fun i => (word i).val) t).squares ≤ Dv)
    (hcircle : ∀ t,(Shapes (fun i => (word i).val) t).circles ≤ Dv) :
    OrientedReferenceMarkedSurvivorProperty (flip := flip) (d := d) (δ := δ)
      (fun code : Fin (2*q) → LiteralIntervalMarkCode (n+1) Dv => rectangularEndpointMarkFamily flip code)
      ⟨word,p,W⟩ := by
  subst p
  refine ⟨overlapMoment_ne_zero_of_witness _ hd _ W,hδ,?_⟩
  exact exists_actual_surviving_oriented_code (fun i => (word i).val) hd l W centered flip L
    hsector hsurvives hrow hcircle

/-- Direct construction of the exact property consumed by the checked
whole original-word marked aggregation theorem. The only remaining caller
bookkeeping is the genuine actual interval labeling of its native factors. -/
theorem actual_oriented_reference_survivor_property {q n Dv δ : ℕ}
    (f : DerivationTree →₀ ℝ) (hd : 0 < d)
    (X : SupportedOriginalWickInput f (2*q*(n+2)))
    (l : TraceOccurrenceLabeling (Shapes X.trees) d m)
    (hl : l.pattern=X.pattern) (centered flip : Fin (2*q) → Bool)
    (L : ∀ i,IntervalLabeling (trees X.trees (flip i)) (labels X.trees l (flip i))
      (copyStart i (flip i)) n (copyEnd i (flip i)))
    (hsector : ∀ i,if centered i then (L i).labels.BacktracksHead else
      ¬(L i).labels.Fresh ∧ ¬(L i).labels.BacktracksHead)
    (hsurvives : Disjoint (uniformBlockMarks (fun i => if centered i then {none} else ∅))
      (wickIsolatedCopies (uniformBlockGroup (fun i => orientedGroup headPairGroup (flip i))) X.witness))
    (hδ : dimensionDeficit X.trees X.pattern=(δ : ℤ))
    (hrow : ∀ t,(Shapes X.trees t).squares ≤ Dv)
    (hcircle : ∀ t,(Shapes X.trees t).circles ≤ Dv) :
    OrientedReferenceMarkedSurvivorProperty (flip := flip) (d := d) (δ := δ)
      (fun code : Fin (2*q) → LiteralIntervalMarkCode (n+1) Dv => rectangularEndpointMarkFamily flip code) X := by
  rcases X with ⟨word,p,W⟩
  exact actual_oriented_reference_survivor_property_core f hd word p W l hl centered flip L
    hsector hsurvives hδ hrow hcircle

end EllipsoidFitting.Graph.OriginalEstimatesProof.ActualOrientedIntervals

end
