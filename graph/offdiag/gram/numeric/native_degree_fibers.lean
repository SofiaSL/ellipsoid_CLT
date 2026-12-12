import graph.offdiag.gram.numeric.strip_state
import graph.offdiag.gram.numeric.dirty_at_label_equiv
import graph.offdiag.gram.actual.short_strip_counts
import graph.numeric

/-!
# Native degree fibers

This module collects the following parts, each in its own section:

- `dirty_strip_step`: A real dirty strip step at a computed label and variable length
- `native_terminal_equiv`: All external numeric terminals equal the native genuine short family
- `native_terminal_metadata`: Actual all-tag and segment metadata of the native terminal bridge
- `native_stream_equiv`: The exact independent stream family on external and native terminals
- `native_stream_degree`: Exact degree through the genuine independent terminal-stream bridge
- `native_degree_fibers`: Genuine finite degree fibers of the native terminal-stream bridge
-/

/-! ## `dirty_strip_step` -/

section

/-! # A real dirty strip step at a computed label and variable length

The source is an actual enabled lower word and one two-port orientation.
The target is an actual word whose selected true physical segment is
long. Surjectivity uses the real original boundary writer and the genuine
raw-index bound; injectivity uses complete raw/all-label recovery.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def GramNumericDirtyStepEnabled {N : ℕ} {r : Fin N}
    (i : Fin N) (X : GramNumericStripState N r) : Prop :=
  GramDirtyStateEnabled (gramNumericActiveLastState i
    (gramNumericLabeledRerootEquiv r i X.word))

noncomputable def GramNumericDirtyStepLong {N : ℕ} {r : Fin N}
    (i : Fin N) (X : GramNumericStripState N r) : Prop :=
  GramDirtyStateLong (gramNumericActiveLastState i
    (gramNumericLabeledRerootEquiv r i X.word))

abbrev GramNumericDirtyStepInput {N : ℕ} (r i : Fin N) :=
  Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // GramNumericDirtyStepEnabled i X}

abbrev GramNumericDirtyStepOutput {N : ℕ} (r i : Fin N) :=
  {X : GramNumericStripState N r // GramNumericDirtyStepLong i X}

noncomputable def gramNumericDirtyStripStepPayload {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i) :
    Σ n : ℕ, Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i :=
  ⟨u.2.val.index, u.1, ⟨u.2.val.word, u.2.property⟩⟩

private noncomputable def dirtyStripInputOfPayload {N : ℕ} (r i : Fin N)
    (t : Σ n : ℕ, Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i) :
    GramNumericDirtyStepInput r i :=
  (t.2.1, ⟨⟨⟨t.1, t.2.2.val⟩, gramNumericDirtyEnabledAt_all_core r i t.2.2⟩,
    t.2.2.property⟩)

private theorem dirtyStripPayload_inputOf {N : ℕ} (r i : Fin N)
    (t : Σ n : ℕ, Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i) :
    gramNumericDirtyStripStepPayload r i (dirtyStripInputOfPayload r i t) = t := by
  rcases t with ⟨n, π, X⟩
  rfl

private theorem dirtyStripPayload_injective {N : ℕ} (r i : Fin N) :
    Function.Injective (gramNumericDirtyStripStepPayload r i) := by
  rintro ⟨π, ⟨⟨⟨n, X⟩, hf⟩, he⟩⟩ ⟨σ, ⟨⟨⟨m, Y⟩, hg⟩, hh⟩⟩ hab
  have hn : n = m := (Sigma.mk.inj hab).1
  subst m
  have hp := eq_of_heq (Sigma.mk.inj hab).2
  have hπ : π = σ := congrArg (fun a : Equiv.Perm (Fin 2) ×
    GramNumericDirtyEnabledAt n N r i => a.1) hp
  have hx : X = Y := congrArg (fun a : Equiv.Perm (Fin 2) ×
    GramNumericDirtyEnabledAt n N r i => a.2.val) hp
  subst σ
  subst Y
  rfl

noncomputable def gramNumericDirtyStripStepReadData {N : ℕ} (r i : Fin N)
    (u : Σ n : ℕ, Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i) :
    Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r :=
  ⟨u.1+1, (gramNumericDirtyAtLabelEquiv u.1 r i u.2).val⟩

private theorem dirtyStripIndexedRead_injective {N : ℕ} (r i : Fin N) :
    Function.Injective (gramNumericDirtyStripStepReadData r i) := by
  unfold gramNumericDirtyStripStepReadData
  exact gramNumericStripIndexedMap_injective
    (A := fun n => Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i)
    (B := fun n => GramNumericLabeledLastRootConfiguration n N r) 1
    (fun n u => (gramNumericDirtyAtLabelEquiv n r i u).val)
    (fun n => Subtype.val_injective.comp (gramNumericDirtyAtLabelEquiv n r i).injective)

private noncomputable def dirtyStripOutputOfWord {n N : ℕ} (r i : Fin N)
    (X : GramNumericLabeledLastRootConfiguration (n+1) N r)
    (hf : ∀ v : GramIntrinsicDamagedVertex X.val.1.1, GramIntrinsicBridgeCore X.val.1.1 v)
    (hl : GramDirtyStateLong (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X))) :
    GramNumericDirtyStepOutput r i :=
  ⟨⟨⟨n+1, X⟩, hf⟩, hl⟩

private noncomputable def dirtyStripOutputFromRecord {n N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i) :
    GramNumericDirtyStepOutput r i :=
  let Y := gramNumericDirtyAtLabelEquiv n r i u
  dirtyStripOutputOfWord (n := n) (N := N) r i Y.val
    (gramNumericDirtyAtLabelEquiv_all_core n r i u) Y.property

private theorem dirtyStripOutputFromRecord_data {n N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i) :
    (dirtyStripOutputFromRecord r i u).val.data =
      (⟨n+1, (gramNumericDirtyAtLabelEquiv n r i u).val⟩ :
        Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r) := rfl

noncomputable def gramNumericDirtyStripStepRead {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i) : GramNumericDirtyStepOutput r i :=
  dirtyStripOutputFromRecord (n := (gramNumericDirtyStripStepPayload r i u).1) r i (gramNumericDirtyStripStepPayload r i u).2

theorem gramNumericDirtyStripStepRead_data {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i) :
    (gramNumericDirtyStripStepRead r i u).val.data =
      gramNumericDirtyStripStepReadData r i (gramNumericDirtyStripStepPayload r i u) :=
  dirtyStripOutputFromRecord_data r i (gramNumericDirtyStripStepPayload r i u).2

theorem gramNumericDirtyStripStepRead_index {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i) :
    (gramNumericDirtyStripStepRead r i u).val.index = u.2.val.index+1 :=
  congrArg Sigma.fst (gramNumericDirtyStripStepRead_data r i u)

theorem gramNumericDirtyStripStepRead_deficit {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i) :
    (gramNumericDirtyStripStepRead r i u).val.deficit = u.2.val.deficit := by
  have hd := congrArg (fun D : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r =>
    gramDimensionDeficit D.2.val.1.1) (gramNumericDirtyStripStepRead_data r i u)
  exact hd.trans (gramNumericDirtyAtLabelEquiv_deficit
    (gramNumericDirtyStripStepPayload r i u).1 r i (gramNumericDirtyStripStepPayload r i u).2)

theorem gramNumericDirtyStripStepRead_units {N : ℕ} (r i : Fin N)
    (u : GramNumericDirtyStepInput r i)
    (hri : gramNumericLabeledRepresentative u.2.val.word.val i = i) :
    (gramNumericDirtyStripStepRead r i u).val.units = u.2.val.units+1 := by
  have hd := congrArg (fun D : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r =>
    gramNumericLabeledTotalStripUnits D.2.val) (gramNumericDirtyStripStepRead_data r i u)
  exact hd.trans (gramNumericDirtyAtLabelEquiv_totalStripUnits
    (gramNumericDirtyStripStepPayload r i u).1 r i (gramNumericDirtyStripStepPayload r i u).2 hri)

theorem gramNumericDirtyStripStepRead_injective {N : ℕ} (r i : Fin N) :
    Function.Injective (gramNumericDirtyStripStepRead r i) := by
  intro a b hab
  have hd := congrArg (fun Z : GramNumericDirtyStepOutput r i => Z.val.data) hab
  have he := (gramNumericDirtyStripStepRead_data r i a).symm.trans (hd.trans (gramNumericDirtyStripStepRead_data r i b))
  exact dirtyStripPayload_injective r i (dirtyStripIndexedRead_injective r i he)

private theorem dirtyStripReadData_covers {m N : ℕ} (r i : Fin N)
    (Y : GramNumericDirtyLongAt m N r i) :
    ∃ t : Σ n : ℕ, Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i,
      gramNumericDirtyStripStepReadData r i t =
        (⟨m+1, Y.val⟩ : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r) := by
  unfold gramNumericDirtyStripStepReadData
  exact gramNumericStripIndexedSubtypeRead_covers
    (A := fun n => Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i)
    (B := fun n => GramNumericLabeledLastRootConfiguration n N r) 1
    (fun _ X => GramDirtyStateLong
      (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X)))
    (fun n => gramNumericDirtyAtLabelEquiv n r i) m Y

private theorem dirtyStripRead_covers {m N : ℕ} (r i : Fin N)
    (X : GramNumericLabeledLastRootConfiguration (m+1) N r)
    (hf : ∀ v : GramIntrinsicDamagedVertex X.val.1.1, GramIntrinsicBridgeCore X.val.1.1 v)
    (hl : GramDirtyStateLong (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X))) :
    ∃ a : GramNumericDirtyStepInput r i,
      gramNumericDirtyStripStepRead r i a = (⟨⟨⟨m+1, X⟩, hf⟩, hl⟩ : GramNumericDirtyStepOutput r i) := by
  obtain ⟨t, ht⟩ := dirtyStripReadData_covers r i (⟨X, hl⟩ : GramNumericDirtyLongAt m N r i)
  let a := dirtyStripInputOfPayload r i t
  refine ⟨a, ?_⟩
  apply Subtype.ext
  apply GramNumericStripState.ext
  have hd := gramNumericDirtyStripStepRead_data r i a
  have hp := congrArg (gramNumericDirtyStripStepReadData r i) (dirtyStripPayload_inputOf r i t)
  exact hd.trans (hp.trans ht)

theorem gramNumericDirtyStripStepRead_surjective {N : ℕ} (r i : Fin N) :
    Function.Surjective (gramNumericDirtyStripStepRead r i) := by
  rintro ⟨⟨⟨n, X⟩, hf⟩, hl⟩
  have hn : 2 ≤ n := gramNumericLabeledLong_raw_index
    (gramNumericLabeledNormalize X.val i).val i hl.2.2
  cases n with
  | zero => omega
  | succ m => exact dirtyStripRead_covers r i X hf hl

/-- A genuine dynamic local family equivalence. Its inverse is backed by
the constructed real boundary contraction, never by a raw oracle field. -/
noncomputable def gramNumericDirtyStripStepEquiv {N : ℕ} (r i : Fin N) :
    GramNumericDirtyStepInput r i ≃ GramNumericDirtyStepOutput r i :=
  Equiv.ofBijective (gramNumericDirtyStripStepRead r i)
    ⟨gramNumericDirtyStripStepRead_injective r i, gramNumericDirtyStripStepRead_surjective r i⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `native_terminal_equiv` -/

section

/-! # All external numeric terminals equal the native genuine short family

The actual variable-length terminal is first repacked with all its labels.
Its derived scalar short scheme is bounded by the real occurrence ledger.
The label bijection then fixes the unique external cardinality, yielding
exactly the native91 family without any additional label entropy.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramActualLastTaggedShortSchemeNumericLabels (δ N : ℕ) (r : Fin N):=
  ΣS : GramActualLastTaggedShortCoreScheme δ,
    NumericRootedLabels (GramIntrinsicTaggedCorePort S.val.1.2.val.1) r S.val.2

noncomputable def gramActualLastShortTerminalLabelsEquiv (δ N : ℕ) (r : Fin N) :
    GramActualLastShortTerminalNumericLabels δ N r ≃
      GramActualLastTaggedShortSchemeNumericLabels δ N r:=
  numericRootedLabelSigmaEquiv r (gramActualLastShortTerminalEquiv δ)
    (fun t=>GramIntrinsicTaggedCorePort t.2.val.1.1)
    (fun S=>GramIntrinsicTaggedCorePort S.val.1.2.val.1)
    (fun t=>t.2.val.2.val) (fun S=>S.val.2)
    (fun _=>Equiv.refl _) (fun _=>rfl)

noncomputable def gramNumericShortTerminalAtSchemeEquiv (δ N : ℕ) (r : Fin N) :
    GramNumericShortTerminal δ N r ≃ GramActualLastTaggedShortSchemeNumericLabels δ N r:=
  (gramNumericShortTerminalLabelsEquiv δ N r).trans
    (gramActualLastShortTerminalLabelsEquiv δ N r)

abbrev GramNumericAllShortTerminal (δ : ℕ):=
  ΣL : ℕ,GramNumericShortTerminal δ (L+1) (0 : Fin (L+1))

noncomputable def gramNumericShortTerminalLabelSwap (δ : ℕ) :
    (ΣL : ℕ,GramActualLastTaggedShortSchemeNumericLabels δ (L+1) (0 : Fin (L+1))) ≃
      (ΣS : GramActualLastTaggedShortCoreScheme δ,
        ΣL : ℕ,NumericRootedLabels (GramIntrinsicTaggedCorePort S.val.1.2.val.1)
          (0 : Fin (L+1)) S.val.2) where
  toFun x:=⟨x.2.1,x.1,x.2.2⟩
  invFun x:=⟨x.2.1,x.1,x.2.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

noncomputable def gramNumericAllShortTerminalEquiv (δ : ℕ) :
    GramNumericAllShortTerminal δ ≃ GramActualLabeledShortCoreScheme δ:=
  ((Equiv.sigmaCongrRight (fun L=>gramNumericShortTerminalAtSchemeEquiv δ (L+1)
    (0 : Fin (L+1)))).trans (gramNumericShortTerminalLabelSwap δ)).trans
      (Equiv.sigmaCongrRight (fun S=>numericSuccRootedLabelsEquiv S.val.2))

 theorem gramNumericAllShortTerminalEquiv_length {δ : ℕ} (X : GramNumericAllShortTerminal δ) :
    (gramNumericAllShortTerminalEquiv δ X).core.1.val=X.2.val.index+1:=rfl

 theorem gramNumericAllShortTerminalEquiv_weight {δ : ℕ} (X : GramNumericAllShortTerminal δ)
    (d m : ℕ) : gramMinimalColorWeight (gramNumericAllShortTerminalEquiv δ X).core.2.val d m=
      gramMinimalColorWeight X.2.val.word.val.1 d m:=rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `native_terminal_metadata` -/

section

/-! # Actual all-tag and segment metadata of the native terminal bridge

The external positive carrier is cast solely by the real tag cardinality.
Every original label, least true-component representative and frozen or
dirty status is preserved. Coincident original attachment copies remain
separate labels throughout this bridge.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramNumericAllShortTerminalLabelCarrier {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) :
    Fin (X.1+1) ≃ (gramNumericAllShortTerminalEquiv δ X).Label:=
  finCongr (show X.1+1=Nat.card (GramIntrinsicTaggedCorePort
    (gramNumericAllShortTerminalEquiv δ X).pattern) from by
      change X.1+1=Nat.card (GramIntrinsicTaggedCorePort X.2.val.pattern)
      exact (Nat.card_fin (X.1+1)).symm.trans (Nat.card_congr X.2.val.word.val.2))

 theorem gramNumericAllShortTerminalEquiv_label {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (i : Fin (X.1+1)) :
    (gramNumericAllShortTerminalEquiv δ X).labels.val
      (gramNumericAllShortTerminalLabelCarrier X i)=X.2.val.word.val.2 i:=by
  let z:=X.2.val.word.val.2 (0 : Fin (X.1+1))
  let x:ΣL : ℕ,NumericRootedLabels (GramIntrinsicTaggedCorePort X.2.val.pattern)
      (0 : Fin (L+1)) z:=⟨X.1,⟨X.2.val.word.val.2,rfl⟩⟩
  change (numericSuccRootedLabelsEquiv z x).val (numericSuccRootedLabelCarrier z x i)=_
  exact numericSuccRootedLabelsEquiv_apply z x i

 theorem gramNumericAllShortTerminalEquiv_labels {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) :
    (gramNumericAllShortTerminalEquiv δ X).labels.val=
      (gramNumericAllShortTerminalLabelCarrier X).symm.trans X.2.val.word.val.2:=by
  apply Equiv.ext
  intro j
  have h:=gramNumericAllShortTerminalEquiv_label X
    ((gramNumericAllShortTerminalLabelCarrier X).symm j)
  change (gramNumericAllShortTerminalEquiv δ X).labels.val j=
    X.2.val.word.val.2 ((gramNumericAllShortTerminalLabelCarrier X).symm j)
  simpa only [Equiv.apply_symm_apply] using h

 theorem gramNumericAllShortTerminalEquiv_representative {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (i : Fin (X.1+1)) :
    (gramNumericAllShortTerminalEquiv δ X).representative
      (gramNumericAllShortTerminalLabelCarrier X i)=
        gramNumericAllShortTerminalLabelCarrier X
          (gramNumericLabeledRepresentative X.2.val.word.val i):=by
  change finiteLabelSegmentRepresentative (gramNumericAllShortTerminalEquiv δ X).labels.val
      (gramIntrinsicTaggedCorePortSegment X.2.val.pattern) _
      (gramNumericAllShortTerminalLabelCarrier X i)=_
  rw [gramNumericAllShortTerminalEquiv_labels]
  exact finiteLabelSegmentRepresentative_finCongr X.2.val.word.val.2
    (gramIntrinsicTaggedCorePortSegment X.2.val.pattern)
    (gramIntrinsicTaggedCorePortSegment_surjective X.2.val.pattern X.2.val.pairing (by omega)
      ⟨(X.2.val.word.val.2 i).1.val,(X.2.val.word.val.2 i).1.property⟩) _ i

 theorem gramNumericAllShortTerminalEquiv_frozen_iff {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (i : Fin (X.1+1)) :
    (gramNumericAllShortTerminalEquiv δ X).frozen
      (gramNumericAllShortTerminalLabelCarrier X i) ↔
        Nat.card (GramIntrinsicSegmentPhysicalEdge X.2.val.pattern
          (gramIntrinsicTaggedCorePortSegment X.2.val.pattern (X.2.val.word.val.2 i)))≤2:=by
  change Nat.card (GramIntrinsicSegmentPhysicalEdge X.2.val.pattern
    (gramIntrinsicTaggedCorePortSegment X.2.val.pattern
      ((gramNumericAllShortTerminalEquiv δ X).labels.val
        (gramNumericAllShortTerminalLabelCarrier X i))))≤2 ↔ _
  rw [gramNumericAllShortTerminalEquiv_label]

 theorem gramNumericAllShortTerminalEquiv_dirty_iff {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (i : Fin (X.1+1)) :
    (gramNumericAllShortTerminalEquiv δ X).dirty
      (gramNumericAllShortTerminalLabelCarrier X i) ↔
        gramIntrinsicSegmentIsDirty X.2.val.pattern X.2.val.pairing
          (gramIntrinsicTaggedCorePortSegment X.2.val.pattern (X.2.val.word.val.2 i)):=by
  change gramIntrinsicSegmentIsDirty X.2.val.pattern X.2.val.pairing
    (gramIntrinsicTaggedCorePortSegment X.2.val.pattern
      ((gramNumericAllShortTerminalEquiv δ X).labels.val
        (gramNumericAllShortTerminalLabelCarrier X i))) ↔ _
  rw [gramNumericAllShortTerminalEquiv_label]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `native_stream_equiv` -/

section

/-! # The exact independent stream family on external and native terminals

Every external true representative carries an arbitrary orientation list;
all other labels and physical bases one/two are empty. The unique actual
carrier cast identifies this with precisely the native independent family.
No original raw-word reconstruction is assumed in this terminal bridge.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

structure GramNumericShortTerminalStreams {δ : ℕ} (X : GramNumericAllShortTerminal δ) where
  orientations : Fin (X.1+1) → List (Equiv.Perm (Fin 2))
  nonrepresentative_empty : ∀i,gramNumericLabeledRepresentative X.2.val.word.val i≠i  →  orientations i=[]
  frozen_empty : ∀i,Nat.card (GramIntrinsicSegmentPhysicalEdge X.2.val.pattern
    (gramIntrinsicTaggedCorePortSegment X.2.val.pattern (X.2.val.word.val.2 i)))≤2  →  orientations i=[]

@[ext] theorem GramNumericShortTerminalStreams.ext {δ : ℕ} {X : GramNumericAllShortTerminal δ}
    (u v : GramNumericShortTerminalStreams X) (h : ∀i,u.orientations i=v.orientations i) : u=v:=by
  cases u with
  | mk a ha hb=>
    cases v with
    | mk b hc hd=>
      have he:a=b:=funext h
      subst b
      rfl

noncomputable def gramNumericShortTerminalStreamsToNative {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (u : GramNumericShortTerminalStreams X) :
    GramActualLabeledStripStreams (gramNumericAllShortTerminalEquiv δ X) where
  orientations j:=u.orientations ((gramNumericAllShortTerminalLabelCarrier X).symm j)
  nonrepresentative_empty:=by
    intro j hn
    let E:=gramNumericAllShortTerminalLabelCarrier X
    let i:=E.symm j
    apply u.nonrepresentative_empty i
    intro hi
    apply hn
    have hr:=gramNumericAllShortTerminalEquiv_representative X i
    change (gramNumericAllShortTerminalEquiv δ X).representative (E i)=
      E (gramNumericLabeledRepresentative X.2.val.word.val i) at hr
    rw [hi] at hr
    simpa only [i,Equiv.apply_symm_apply] using hr
  frozen_empty:=by
    intro j hj
    let E:=gramNumericAllShortTerminalLabelCarrier X
    apply u.frozen_empty (E.symm j)
    apply (gramNumericAllShortTerminalEquiv_frozen_iff X (E.symm j)).mp
    simpa only [E,Equiv.apply_symm_apply] using hj

noncomputable def gramNumericShortTerminalStreamsOfNative {δ : ℕ}
    (X : GramNumericAllShortTerminal δ)
    (u : GramActualLabeledStripStreams (gramNumericAllShortTerminalEquiv δ X)) :
    GramNumericShortTerminalStreams X where
  orientations i:=u.orientations (gramNumericAllShortTerminalLabelCarrier X i)
  nonrepresentative_empty:=by
    intro i hn
    apply u.nonrepresentative_empty
    intro hi
    rw [gramNumericAllShortTerminalEquiv_representative] at hi
    exact hn ((gramNumericAllShortTerminalLabelCarrier X).injective hi)
  frozen_empty:=by
    intro i hi
    exact u.frozen_empty _ ((gramNumericAllShortTerminalEquiv_frozen_iff X i).mpr hi)

noncomputable def gramNumericShortTerminalStreamsEquiv {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) : GramNumericShortTerminalStreams X ≃
      GramActualLabeledStripStreams (gramNumericAllShortTerminalEquiv δ X) where
  toFun:=gramNumericShortTerminalStreamsToNative X
  invFun:=gramNumericShortTerminalStreamsOfNative X
  left_inv u:=by
    apply GramNumericShortTerminalStreams.ext
    intro i
    exact congrArg u.orientations ((gramNumericAllShortTerminalLabelCarrier X).symm_apply_apply i)
  right_inv u:=by
    apply GramActualLabeledStripStreams.ext
    intro i
    exact congrArg u.orientations ((gramNumericAllShortTerminalLabelCarrier X).apply_symm_apply i)

abbrev GramNumericAllShortStripFamily (δ : ℕ):=
  ΣX : GramNumericAllShortTerminal δ,GramNumericShortTerminalStreams X

abbrev GramActualLabeledStripFamily (δ : ℕ):=
  ΣS : GramActualLabeledShortCoreScheme δ,GramActualLabeledStripStreams S

noncomputable def gramNumericNativeStripFamilyEquiv (δ : ℕ) :
    GramNumericAllShortStripFamily δ ≃ GramActualLabeledStripFamily δ:=
  Equiv.sigmaCongr (gramNumericAllShortTerminalEquiv δ) gramNumericShortTerminalStreamsEquiv

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `native_stream_degree` -/

section

/-! # Exact degree through the genuine independent terminal-stream bridge

All stream lengths and computed clean/dirty unit sums are transported by
the unique actual label-carrier cast. The original raw degree is the real
terminal length plus twice each clean and once each dirty extension.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
namespace GramNumericShortTerminalStreams
variable {δ : ℕ} {X : GramNumericAllShortTerminal δ}

noncomputable def cleanUnits (u : GramNumericShortTerminalStreams X) : ℕ:=
  ∑i,if gramIntrinsicSegmentIsDirty X.2.val.pattern X.2.val.pairing
    (gramIntrinsicTaggedCorePortSegment X.2.val.pattern (X.2.val.word.val.2 i)) then 0 else
      (u.orientations i).length

noncomputable def dirtyUnits (u : GramNumericShortTerminalStreams X) : ℕ:=
  ∑i,if gramIntrinsicSegmentIsDirty X.2.val.pattern X.2.val.pairing
    (gramIntrinsicTaggedCorePortSegment X.2.val.pattern (X.2.val.word.val.2 i)) then
      (u.orientations i).length else 0

noncomputable def degree (u : GramNumericShortTerminalStreams X) : ℕ:=
  X.2.val.index+1+2*u.cleanUnits+u.dirtyUnits

end GramNumericShortTerminalStreams

 theorem gramNumericShortTerminalStreamsEquiv_orientation {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (u : GramNumericShortTerminalStreams X)
    (i : Fin (X.1+1)) :
    (gramNumericShortTerminalStreamsEquiv X u).orientations
      (gramNumericAllShortTerminalLabelCarrier X i)=u.orientations i:=by
  exact congrArg u.orientations ((gramNumericAllShortTerminalLabelCarrier X).symm_apply_apply i)

 theorem gramNumericShortTerminalStreamsEquiv_cleanUnits {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (u : GramNumericShortTerminalStreams X) :
    (gramNumericShortTerminalStreamsEquiv X u).cleanUnits=u.cleanUnits:=by
  unfold GramActualLabeledStripStreams.cleanUnits GramNumericShortTerminalStreams.cleanUnits
  rw [←(gramNumericAllShortTerminalLabelCarrier X).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [gramNumericShortTerminalStreamsEquiv_orientation]
  have hd:=gramNumericAllShortTerminalEquiv_dirty_iff X i
  by_cases h:gramIntrinsicSegmentIsDirty X.2.val.pattern X.2.val.pairing
      (gramIntrinsicTaggedCorePortSegment X.2.val.pattern (X.2.val.word.val.2 i))
  · rw [ite_eq_left h,ite_eq_left (hd.mpr h)]
  · rw [ite_eq_right h,ite_eq_right (fun hn=>h (hd.mp hn))]

 theorem gramNumericShortTerminalStreamsEquiv_dirtyUnits {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (u : GramNumericShortTerminalStreams X) :
    (gramNumericShortTerminalStreamsEquiv X u).dirtyUnits=u.dirtyUnits:=by
  unfold GramActualLabeledStripStreams.dirtyUnits GramNumericShortTerminalStreams.dirtyUnits
  rw [←(gramNumericAllShortTerminalLabelCarrier X).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [gramNumericShortTerminalStreamsEquiv_orientation]
  have hd:=gramNumericAllShortTerminalEquiv_dirty_iff X i
  by_cases h:gramIntrinsicSegmentIsDirty X.2.val.pattern X.2.val.pairing
      (gramIntrinsicTaggedCorePortSegment X.2.val.pattern (X.2.val.word.val.2 i))
  · rw [ite_eq_left h,ite_eq_left (hd.mpr h)]
  · rw [ite_eq_right h,ite_eq_right (fun hn=>h (hd.mp hn))]

 theorem gramNumericShortTerminalStreamsEquiv_degree {δ : ℕ}
    (X : GramNumericAllShortTerminal δ) (u : GramNumericShortTerminalStreams X) :
    (gramNumericShortTerminalStreamsEquiv X u).degree=u.degree:=by
  unfold GramActualLabeledStripStreams.degree GramNumericShortTerminalStreams.degree
  rw [gramNumericAllShortTerminalEquiv_length,gramNumericShortTerminalStreamsEquiv_cleanUnits,
    gramNumericShortTerminalStreamsEquiv_dirtyUnits]

 theorem gramNumericNativeStripFamilyEquiv_degree {δ : ℕ} (X : GramNumericAllShortStripFamily δ) :
    (gramNumericNativeStripFamilyEquiv δ X).2.degree=X.2.degree:=
  gramNumericShortTerminalStreamsEquiv_degree X.1 X.2

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `native_degree_fibers` -/

section

/-! # Genuine finite degree fibers of the native terminal-stream bridge

The whole terminal/list equivalence restricts by its proved exact degree
formula. Thus every fixed-degree independent external family is finite
and equals the original native91 degree fiber, without a length cutoff
or extra labeling restriction.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramNumericAllShortStripFamilyAt (δ k : ℕ):=
  {X : GramNumericAllShortStripFamily δ // X.2.degree=k}

noncomputable def gramActualLabeledStripDegreeFiberEquiv (δ k : ℕ) :
    {Y : GramActualLabeledStripFamily δ // Y.2.degree=k} ≃ GramActualLabeledStripFamilyAt δ k where
  toFun Y:=⟨Y.val.1,⟨Y.val.2,Y.property⟩⟩
  invFun Y:=⟨⟨Y.1,Y.2.val⟩,Y.2.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

noncomputable def gramNumericNativeStripDegreeFiberEquiv (δ k : ℕ) :
    GramNumericAllShortStripFamilyAt δ k ≃ GramActualLabeledStripFamilyAt δ k:=
  (Equiv.subtypeEquiv (gramNumericNativeStripFamilyEquiv δ)
    (fun X=>by rw [gramNumericNativeStripFamilyEquiv_degree])).trans
      (gramActualLabeledStripDegreeFiberEquiv δ k)

noncomputable instance gramNumericAllShortStripFamilyAtFintype (δ k : ℕ) :
    Fintype (GramNumericAllShortStripFamilyAt δ k):=
  Fintype.ofEquiv (GramActualLabeledStripFamilyAt δ k) (gramNumericNativeStripDegreeFiberEquiv δ k).symm

end EllipsoidFitting.Graph.CompressedLiftGram

end
