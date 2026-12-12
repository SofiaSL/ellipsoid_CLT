import graph.vertical.root.pair.free.ear_gap_locality
import graph.vertical.root.pair.free.ear

/-!
# Canonical

This module collects the following parts, each in its own section:

- `retained_maps`: Genuine retained original subwords after canonical free-ear pruning
- `gap_locality`: Canonical pruning retains mate-closed chronological gaps
- `deleted_rows`: Complete original subword and deleted-row-path metadata of pruning
-/

/-! ## `retained_maps` -/

section

/-! # Genuine retained original subwords after canonical free-ear pruning

Every computed deletion retains an increasing embedding of each copy's
Gram edges. Their composition fixes all original source slots and
intertwines the actual original mates. The retained range and its
complement are mate closed. Maximal interval classification is separate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

section Facts
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ}

theorem deleteAt_retained (X : Configuration τ k next d m) (s : Site τ k next X.2) :
    ∃ E : ∀ b,Fin ((deleteAt τ k next X s).1 b) ↪ Fin (X.1 b),
      (∀ b,StrictMono (E b)) ∧ Retains τ k next X.2 (deleteAt τ k next X s).2 E := by
  rcases s with ⟨b,e,he⟩|⟨b,q,hq⟩
  · exact ⟨loopRetainedEdges X.1 b e,loopRetainedEdges_strictMono X.1 b e,
      eraseLoopWord_retains τ k next X.2 b e he⟩
  · exact ⟨bubbleRetainedEdges X.1 b q hq.1,bubbleRetainedEdges_strictMono X.1 b q hq.1,
      eraseBubbleWord_retains τ k next X.2 b q hq⟩

theorem canonicalNext_retained (X : Configuration τ k next d m) (h : ¬Reduced τ k next X.2) :
    ∃ E : ∀ b,Fin ((canonicalNext τ k next X h).1 b) ↪ Fin (X.1 b),
      (∀ b,StrictMono (E b)) ∧ Retains τ k next X.2 (canonicalNext τ k next X h).2 E :=
  deleteAt_retained τ k next X _

theorem CanonicalPeels.retained {X Y : Configuration τ k next d m}
    (h : CanonicalPeels τ k next d m X Y) :
    ∃ E : ∀ b,Fin (Y.1 b) ↪ Fin (X.1 b),
      (∀ b,StrictMono (E b)) ∧ Retains τ k next X.2 Y.2 E := by
  induction h with
  | refl X =>
    refine ⟨fun b => Function.Embedding.refl (Fin (X.1 b)),fun b => fun a c h => h,?_⟩
    intro z
    rw [retainedSlotMap_refl,retainedSlotMap_refl]
  | step X hx Y tail ih =>
    obtain ⟨E,hE,hEP⟩:=canonicalNext_retained τ k next X hx
    obtain ⟨F,hF,hFP⟩:=ih
    exact ⟨fun b => (F b).trans (E b),fun b => (hE b).comp (hF b),hEP.comp τ k next hFP⟩

theorem normalize_retained (X : Configuration τ k next d m) :
    ∃ E : ∀ b,Fin ((normalize τ k next X).1 b) ↪ Fin (X.1 b),
      (∀ b,StrictMono (E b)) ∧ Retains τ k next X.2 (normalize τ k next X).2 E :=
  CanonicalPeels.retained τ k next (normalize_peels τ k next X)

noncomputable def normalizedEdges (X : Configuration τ k next d m) :
    ∀ b,Fin ((normalize τ k next X).1 b) ↪ Fin (X.1 b) :=
  Classical.choose (normalize_retained τ k next X)

theorem normalizedEdges_strictMono (X : Configuration τ k next d m) (b : B) :
    StrictMono (normalizedEdges τ k next X b) :=
  (Classical.choose_spec (normalize_retained τ k next X)).1 b

theorem normalizedEdges_retains (X : Configuration τ k next d m) :
    Retains τ k next X.2 (normalize τ k next X).2 (normalizedEdges τ k next X) :=
  (Classical.choose_spec (normalize_retained τ k next X)).2

end Facts

section Closure
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
  {d m : ℕ} {l r : B → ℕ} {X : Word τ k next d m r} {Y : Word τ k next d m l}
  {E : ∀ b,Fin (l b) ↪ Fin (r b)}

omit [Fintype B] in
theorem Retains.mate_mem_range_iff (h : Retains τ k next X Y E)
    (z : GlobalSlots (productDegree τ k r)) :
    X.1.val z ∈ Set.range (retainedSlotMap τ k E) ↔ z ∈ Set.range (retainedSlotMap τ k E) := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨Y.1.val w,?_⟩
    exact (h w).symm.trans ((congrArg X.1.val hw).trans (X.1.property.1 z))
  · rintro ⟨w,rfl⟩
    exact ⟨Y.1.val w,(h w).symm⟩

omit [Fintype B] in
theorem Retains.mate_not_mem_range_iff (h : Retains τ k next X Y E)
    (z : GlobalSlots (productDegree τ k r)) :
    X.1.val z ∉ Set.range (retainedSlotMap τ k E) ↔ z ∉ Set.range (retainedSlotMap τ k E) :=
  not_congr (h.mate_mem_range_iff τ k next z)

end Closure
end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `gap_locality` -/

section

/-! # Canonical pruning retains mate-closed chronological gaps

The actual cut-locality invariant composes along the computed deletion
sequence. The chosen terminal embedding includes this stronger property.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar
section Facts
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ}

theorem deleteAt_retained_intervals (X : Configuration τ k next d m) (s : Site τ k next X.2) :
    ∃ E : ∀ b,Fin ((deleteAt τ k next X s).1 b) ↪ Fin (X.1 b),
      (∀ b,StrictMono (E b)) ∧ Retains τ k next X.2 (deleteAt τ k next X s).2 E ∧
        DeletedIntervals τ k X.2.1 E := by
  rcases s with ⟨b,e,he⟩|⟨b,q,hq⟩
  · exact ⟨loopRetainedEdges X.1 b e,loopRetainedEdges_strictMono X.1 b e,
      eraseLoopWord_retains τ k next X.2 b e he,
      eraseLoopWord_deletedIntervals τ k next X.2 b e he⟩
  · exact ⟨bubbleRetainedEdges X.1 b q hq.1,bubbleRetainedEdges_strictMono X.1 b q hq.1,
      eraseBubbleWord_retains τ k next X.2 b q hq,
      eraseBubbleWord_deletedIntervals τ k next X.2 b q hq⟩

theorem canonicalNext_retained_intervals (X : Configuration τ k next d m)
    (h : ¬Reduced τ k next X.2) :
    ∃ E : ∀ b,Fin ((canonicalNext τ k next X h).1 b) ↪ Fin (X.1 b),
      (∀ b,StrictMono (E b)) ∧ Retains τ k next X.2 (canonicalNext τ k next X h).2 E ∧
        DeletedIntervals τ k X.2.1 E := deleteAt_retained_intervals τ k next X _

theorem CanonicalPeels.retained_intervals {X Y : Configuration τ k next d m}
    (h : CanonicalPeels τ k next d m X Y) :
    ∃ E : ∀ b,Fin (Y.1 b) ↪ Fin (X.1 b),
      (∀ b,StrictMono (E b)) ∧ Retains τ k next X.2 Y.2 E ∧ DeletedIntervals τ k X.2.1 E := by
  induction h with
  | refl X =>
    refine ⟨fun b => Function.Embedding.refl (Fin (X.1 b)),fun b => fun a c h => h,?_,?_⟩
    · intro z
      rw [retainedSlotMap_refl,retainedSlotMap_refl]
    · exact DeletedIntervals.refl τ k X.2.1
  | step X hx Y tail ih =>
    obtain ⟨E,hE,hEP,hEL⟩:=canonicalNext_retained_intervals τ k next X hx
    obtain ⟨F,hF,hFP,hFL⟩:=ih
    exact ⟨fun b => (F b).trans (E b),fun b => (hE b).comp (hF b),
      Retains.comp τ k next hEP hFP,DeletedIntervals.comp τ k next hEP hE hEL hFL⟩

theorem normalize_retained_intervals (X : Configuration τ k next d m) :
    ∃ E : ∀ b,Fin ((normalize τ k next X).1 b) ↪ Fin (X.1 b),
      (∀ b,StrictMono (E b)) ∧ Retains τ k next X.2 (normalize τ k next X).2 E ∧
        DeletedIntervals τ k X.2.1 E :=
  CanonicalPeels.retained_intervals τ k next (normalize_peels τ k next X)

noncomputable def normalizedGapEdges (X : Configuration τ k next d m) :
    ∀ b,Fin ((normalize τ k next X).1 b) ↪ Fin (X.1 b) :=
  Classical.choose (normalize_retained_intervals τ k next X)

theorem normalizedGapEdges_strictMono (X : Configuration τ k next d m) (b : B) :
    StrictMono (normalizedGapEdges τ k next X b) :=
  (Classical.choose_spec (normalize_retained_intervals τ k next X)).1 b

theorem normalizedGapEdges_retains (X : Configuration τ k next d m) :
    Retains τ k next X.2 (normalize τ k next X).2 (normalizedGapEdges τ k next X) :=
  (Classical.choose_spec (normalize_retained_intervals τ k next X)).2.1

theorem normalizedGapEdges_deletedIntervals (X : Configuration τ k next d m) :
    DeletedIntervals τ k X.2.1 (normalizedGapEdges τ k next X) :=
  (Classical.choose_spec (normalize_retained_intervals τ k next X)).2.2

end Facts
end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end

/-! ## `deleted_rows` -/

section

/-! # Complete original subword and deleted-row-path metadata of pruning

The record contains the actual increasing retained edge maps and proved
original-mate/path laws. It contains no raw reconstruction oracle and
asserts no independent family or counting result.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.VerticalRootPairGramWick
open InitialWrapHermite
variable {B : Type*} [Fintype B]
namespace ProtectedFreeEar

private theorem retainedPositionMap_identity {n : ℕ} (a : Fin (n+1)) :
    retainedPositionMap (Function.Embedding.refl (Fin n)) a=a := by
  refine Fin.cases ?_ (fun e => ?_) a
  · exact retainedPositionMap_zero _
  · rw [retainedPositionMap_succ]
    rfl

omit [Fintype B] in
private theorem retainedRowMap_identity (τ : B → FramedShape) (l : B → ℕ) (a : PhysicalRow τ l) :
    retainedRowMap τ (fun b => Function.Embedding.refl (Fin (l b))) a=a := by
  cases a with
  | inl a => rfl
  | inr a =>
    rcases a with ⟨b,a⟩
    change (Sum.inr (Sigma.mk b (retainedPositionMap (Function.Embedding.refl (Fin (l b))) a)) : PhysicalRow τ l)=_
    rw [retainedPositionMap_identity]

structure PruningSubword (τ : B → FramedShape) (k : B → Fin 3) (next : B → B)
    {d m : ℕ} (X Y : Configuration τ k next d m) where
  edges : ∀ b,Fin (Y.1 b) ↪ Fin (X.1 b)
  increasing : ∀ b,StrictMono (edges b)
  mates : Retains τ k next X.2 Y.2 edges
  intervals : DeletedIntervals τ k X.2.1 edges
  rows : DeletedRowRetains τ k X.2.1 edges

section Actual
variable (τ : B → FramedShape) (k : B → Fin 3) (next : B → B) {d m : ℕ}

noncomputable def pruningSubword_refl (X : Configuration τ k next d m) : PruningSubword τ k next X X where
  edges b := Function.Embedding.refl (Fin (X.1 b))
  increasing b := fun a c h => h
  mates := by
    intro z
    rw [retainedSlotMap_refl,retainedSlotMap_refl]
  intervals := DeletedIntervals.refl τ k X.2.1
  rows := by
    intro z
    rw [retainedSlotMap_refl,retainedRowMap_identity]

noncomputable def pruningSubword_comp {X U Y : Configuration τ k next d m}
    (E : PruningSubword τ k next X U) (F : PruningSubword τ k next U Y) : PruningSubword τ k next X Y where
  edges b := (F.edges b).trans (E.edges b)
  increasing b := (E.increasing b).comp (F.increasing b)
  mates := Retains.comp τ k next E.mates F.mates
  intervals := DeletedIntervals.comp τ k next E.mates E.increasing E.intervals F.intervals
  rows := DeletedRowRetains.comp τ k next E.mates E.rows F.rows

noncomputable def deleteAtPruningSubword (X : Configuration τ k next d m) (s : Site τ k next X.2) :
    PruningSubword τ k next X (deleteAt τ k next X s) := by
  rcases s with ⟨b,e,he⟩|⟨b,q,hq⟩
  · exact ⟨loopRetainedEdges X.1 b e,loopRetainedEdges_strictMono X.1 b e,
      eraseLoopWord_retains τ k next X.2 b e he,
      eraseLoopWord_deletedIntervals τ k next X.2 b e he,
      eraseLoopWord_deletedRowRetains τ k next X.2 b e he⟩
  · exact ⟨bubbleRetainedEdges X.1 b q hq.1,bubbleRetainedEdges_strictMono X.1 b q hq.1,
      eraseBubbleWord_retains τ k next X.2 b q hq,
      eraseBubbleWord_deletedIntervals τ k next X.2 b q hq,
      eraseBubbleWord_deletedRowRetains τ k next X.2 b q hq⟩

theorem CanonicalPeels.pruningSubword_nonempty {X Y : Configuration τ k next d m}
    (h : CanonicalPeels τ k next d m X Y) : Nonempty (PruningSubword τ k next X Y) := by
  induction h with
  | refl X => exact ⟨pruningSubword_refl τ k next X⟩
  | step X hx Y tail ih =>
    obtain ⟨F⟩:=ih
    exact ⟨pruningSubword_comp τ k next (deleteAtPruningSubword τ k next X _) F⟩

noncomputable def normalizedPruningSubword (X : Configuration τ k next d m) :
    PruningSubword τ k next X (normalize τ k next X) :=
  Classical.choice (CanonicalPeels.pruningSubword_nonempty τ k next (normalize_peels τ k next X))

end Actual
end ProtectedFreeEar
end EllipsoidFitting.Graph.VerticalRootPairGramWick

end
