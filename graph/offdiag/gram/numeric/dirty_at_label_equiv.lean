import graph.offdiag.gram.last.short_terminal_equiv
import graph.offdiag.gram.numeric.strip_state
import graph.numeric
import graph.offdiag.gram.numeric.clean_at_label_equiv
import graph.offdiag.gram.actual.short_strip_counts
import graph.offdiag.gram.dirty.primitive_metadata
import graph.offdiag.gram.dirty.source_state_segments
import graph.offdiag.gram.numeric.labeled

/-!
# Dirty at label equiv

This module collects the following parts, each in its own section:

- `short_terminal_labels`: Zero-unit numeric terminals retain all original labels
- `clean_strip_step`: A real clean strip step at a computed label and variable length
- `dirty_strip_reader`: The genuine dirty primitive preserves every numeric label
- `dirty_primitive_equiv`: Actual independent dirty numeric primitive equivalence
- `dirty_source_counts`: Actual original source counts through the independent dirty reader
- `dirty_strip_units`: One genuine dirty primitive adds one scheduled unit
- `dirty_at_label_equiv`
-/

/-! ## `short_terminal_labels` -/

section

/-! # Zero-unit numeric terminals retain all original labels

The zero-unit condition is exactly the actual all-segment shortness
condition. Repacking the genuine word and all its rooted labels yields
a literal inverse presentation, before any numeric carrier is eliminated.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramNumericShortTerminal (δ N : ℕ) (r : Fin N):=
  {X : GramNumericStripState N r // X.units=0 ∧ X.deficit.toNat=δ}

abbrev GramActualLastShortTerminalNumericLabels (δ N : ℕ) (r : Fin N):=
  Σt : GramActualLastShortTerminal δ,
    NumericRootedLabels (GramIntrinsicTaggedCorePort t.2.val.1.1) r t.2.val.2.val

noncomputable def gramNumericShortTerminalToLabels {δ N : ℕ} {r : Fin N}
    (X : GramNumericShortTerminal δ N r) : GramActualLastShortTerminalNumericLabels δ N r:=by
  let Y:=gramNumericActiveLastState r X.val.word
  have hs:∀C : GramIntrinsicCoreSegmentClass X.val.pattern,
      Nat.card (GramIntrinsicSegmentPhysicalEdge X.val.pattern C)≤4:=
    (gramNumericLabeledTotalStripUnits_eq_zero_iff_segments X.val.word.val r).mp X.property.1
  exact ⟨⟨X.val.index,⟨Y,X.val.all_core,X.property.2,hs⟩⟩,⟨X.val.word.val.2,rfl⟩⟩

noncomputable def gramNumericShortTerminalOfLabels {δ N : ℕ} {r : Fin N}
    (Y : GramActualLastShortTerminalNumericLabels δ N r) : GramNumericShortTerminal δ N r:=by
  let W:=gramNumericLastStateWithLabels r Y.1.2.val Y.2.val Y.2.property
  let X:GramNumericStripState N r:=⟨⟨Y.1.1,W⟩,Y.1.2.property.1⟩
  have ht:X.units=0:=
    (gramNumericLabeledTotalStripUnits_eq_zero_iff_segments W.val r).mpr Y.1.2.property.2.2
  exact ⟨X,ht,Y.1.2.property.2.1⟩

noncomputable def gramNumericShortTerminalLabelsEquiv (δ N : ℕ) (r : Fin N) :
    GramNumericShortTerminal δ N r ≃ GramActualLastShortTerminalNumericLabels δ N r where
  toFun:=gramNumericShortTerminalToLabels
  invFun:=gramNumericShortTerminalOfLabels
  left_inv:=by
    rintro ⟨⟨⟨n,⟨⟨A,e⟩,hr⟩⟩,hf⟩,ht,hd⟩
    rfl
  right_inv:=by
    rintro ⟨⟨n,⟨⟨A,⟨z,hz⟩⟩,hf,hd,hs⟩⟩,⟨e,he⟩⟩
    change Fin N ≃ GramIntrinsicTaggedCorePort A.1 at e
    change e r=z at he
    subst z
    rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `clean_strip_step` -/

section

/-! # A real clean strip step at a computed label and variable length

The source is an actual enabled lower word and one two-port orientation.
The target is an actual word whose selected true physical segment is
long. Surjectivity uses the real original boundary writer and the genuine
raw-index bound; injectivity uses complete raw/all-label recovery.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def GramNumericCleanStepEnabled {N : ℕ} {r : Fin N}
    (i : Fin N) (X : GramNumericStripState N r) : Prop :=
  GramCleanStateEnabled (gramNumericActiveLastState i
    (gramNumericLabeledRerootEquiv r i X.word))

noncomputable def GramNumericCleanStepLong {N : ℕ} {r : Fin N}
    (i : Fin N) (X : GramNumericStripState N r) : Prop :=
  GramCleanStateLong (gramNumericActiveLastState i
    (gramNumericLabeledRerootEquiv r i X.word))

abbrev GramNumericCleanStepInput {N : ℕ} (r i : Fin N) :=
  Equiv.Perm (Fin 2) × {X : GramNumericStripState N r // GramNumericCleanStepEnabled i X}

abbrev GramNumericCleanStepOutput {N : ℕ} (r i : Fin N) :=
  {X : GramNumericStripState N r // GramNumericCleanStepLong i X}

/-- Injectivity through a genuine natural index shift is a literal Sigma
fact; it does not unfold a concrete graph reader. -/
theorem gramNumericStripIndexedMap_injective {A B : ℕ → Type*} (c : ℕ)
    (f : ∀ n, A n → B (n+c)) (hf : ∀ n, Function.Injective (f n)) :
    Function.Injective (fun x : Sigma A => (⟨x.1+c, f x.1 x.2⟩ : Sigma B)) := by
  rintro ⟨n, x⟩ ⟨m, y⟩ h
  have hi : n+c = m+c := congrArg Sigma.fst h
  have hn : n = m := Nat.add_right_cancel hi
  subst m
  have hx : x = y := hf n (eq_of_heq (Sigma.mk.inj h).2)
  subst y
  rfl

/-- Surjectivity of a shifted indexed subtype map is proved before any
concrete raw reader is specialized. -/
theorem gramNumericStripIndexedSubtypeRead_covers
    {A B : ℕ → Type*} (c : ℕ) (Q : ∀ n, B (n+c) → Prop)
    (f : ∀ n, A n ≃ {b : B (n+c) // Q n b}) (m : ℕ)
    (Y : {b : B (m+c) // Q m b}) :
    ∃ t : Sigma A,
      (⟨t.1+c, (f t.1 t.2).val⟩ : Sigma B) = ⟨m+c, Y.val⟩ := by
  obtain ⟨u, hu⟩ := (f m).surjective Y
  refine ⟨⟨m,u⟩, ?_⟩
  exact congrArg (fun T : {b : B (m+c) // Q m b} =>
    (⟨m+c,T.val⟩ : Sigma B)) hu

noncomputable def gramNumericCleanStripStepPayload {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i) :
    Σ n : ℕ, Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i :=
  ⟨u.2.val.index, u.1, ⟨u.2.val.word, u.2.property⟩⟩

private noncomputable def cleanStripInputOfPayload {N : ℕ} (r i : Fin N)
    (t : Σ n : ℕ, Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i) :
    GramNumericCleanStepInput r i :=
  (t.2.1, ⟨⟨⟨t.1, t.2.2.val⟩, gramNumericCleanEnabledAt_all_core r i t.2.2⟩,
    t.2.2.property⟩)

private theorem cleanStripPayload_inputOf {N : ℕ} (r i : Fin N)
    (t : Σ n : ℕ, Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i) :
    gramNumericCleanStripStepPayload r i (cleanStripInputOfPayload r i t) = t := by
  rcases t with ⟨n, π, X⟩
  rfl

private theorem cleanStripPayload_injective {N : ℕ} (r i : Fin N) :
    Function.Injective (gramNumericCleanStripStepPayload r i) := by
  rintro ⟨π, ⟨⟨⟨n, X⟩, hf⟩, he⟩⟩ ⟨σ, ⟨⟨⟨m, Y⟩, hg⟩, hh⟩⟩ hab
  have hn : n = m := (Sigma.mk.inj hab).1
  subst m
  have hp := eq_of_heq (Sigma.mk.inj hab).2
  have hπ : π = σ := congrArg (fun a : Equiv.Perm (Fin 2) ×
    GramNumericCleanEnabledAt n N r i => a.1) hp
  have hx : X = Y := congrArg (fun a : Equiv.Perm (Fin 2) ×
    GramNumericCleanEnabledAt n N r i => a.2.val) hp
  subst σ
  subst Y
  rfl

noncomputable def gramNumericCleanStripStepReadData {N : ℕ} (r i : Fin N)
    (u : Σ n : ℕ, Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i) :
    Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r :=
  ⟨u.1+2, (gramNumericCleanAtLabelEquiv u.1 r i u.2).val⟩

private theorem cleanStripIndexedRead_injective {N : ℕ} (r i : Fin N) :
    Function.Injective (gramNumericCleanStripStepReadData r i) := by
  unfold gramNumericCleanStripStepReadData
  exact gramNumericStripIndexedMap_injective
    (A := fun n => Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i)
    (B := fun n => GramNumericLabeledLastRootConfiguration n N r) 2
    (fun n u => (gramNumericCleanAtLabelEquiv n r i u).val)
    (fun n => Subtype.val_injective.comp (gramNumericCleanAtLabelEquiv n r i).injective)

private noncomputable def cleanStripOutputOfWord {n N : ℕ} (r i : Fin N)
    (X : GramNumericLabeledLastRootConfiguration (n+2) N r)
    (hf : ∀ v : GramIntrinsicDamagedVertex X.val.1.1, GramIntrinsicBridgeCore X.val.1.1 v)
    (hl : GramCleanStateLong (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X))) :
    GramNumericCleanStepOutput r i :=
  ⟨⟨⟨n+2, X⟩, hf⟩, hl⟩

private noncomputable def cleanStripOutputFromRecord {n N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i) :
    GramNumericCleanStepOutput r i :=
  let Y := gramNumericCleanAtLabelEquiv n r i u
  cleanStripOutputOfWord (n := n) (N := N) r i Y.val
    (gramNumericCleanAtLabelEquiv_all_core n r i u) Y.property

private theorem cleanStripOutputFromRecord_data {n N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i) :
    (cleanStripOutputFromRecord r i u).val.data =
      (⟨n+2, (gramNumericCleanAtLabelEquiv n r i u).val⟩ :
        Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r) := rfl

noncomputable def gramNumericCleanStripStepRead {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i) : GramNumericCleanStepOutput r i :=
  cleanStripOutputFromRecord (n := (gramNumericCleanStripStepPayload r i u).1) r i (gramNumericCleanStripStepPayload r i u).2

theorem gramNumericCleanStripStepRead_data {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i) :
    (gramNumericCleanStripStepRead r i u).val.data =
      gramNumericCleanStripStepReadData r i (gramNumericCleanStripStepPayload r i u) :=
  cleanStripOutputFromRecord_data r i (gramNumericCleanStripStepPayload r i u).2

theorem gramNumericCleanStripStepRead_index {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i) :
    (gramNumericCleanStripStepRead r i u).val.index = u.2.val.index+2 :=
  congrArg Sigma.fst (gramNumericCleanStripStepRead_data r i u)

theorem gramNumericCleanStripStepRead_deficit {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i) :
    (gramNumericCleanStripStepRead r i u).val.deficit = u.2.val.deficit := by
  have hd := congrArg (fun D : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r =>
    gramDimensionDeficit D.2.val.1.1) (gramNumericCleanStripStepRead_data r i u)
  exact hd.trans (gramNumericCleanAtLabelEquiv_deficit
    (gramNumericCleanStripStepPayload r i u).1 r i (gramNumericCleanStripStepPayload r i u).2)

theorem gramNumericCleanStripStepRead_units {N : ℕ} (r i : Fin N)
    (u : GramNumericCleanStepInput r i)
    (hri : gramNumericLabeledRepresentative u.2.val.word.val i = i) :
    (gramNumericCleanStripStepRead r i u).val.units = u.2.val.units+1 := by
  have hd := congrArg (fun D : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r =>
    gramNumericLabeledTotalStripUnits D.2.val) (gramNumericCleanStripStepRead_data r i u)
  exact hd.trans (gramNumericCleanAtLabelEquiv_totalStripUnits
    (gramNumericCleanStripStepPayload r i u).1 r i (gramNumericCleanStripStepPayload r i u).2 hri)

theorem gramNumericCleanStripStepRead_injective {N : ℕ} (r i : Fin N) :
    Function.Injective (gramNumericCleanStripStepRead r i) := by
  intro a b hab
  have hd := congrArg (fun Z : GramNumericCleanStepOutput r i => Z.val.data) hab
  have he := (gramNumericCleanStripStepRead_data r i a).symm.trans (hd.trans (gramNumericCleanStripStepRead_data r i b))
  exact cleanStripPayload_injective r i (cleanStripIndexedRead_injective r i he)

private theorem cleanStripReadData_covers {m N : ℕ} (r i : Fin N)
    (Y : GramNumericCleanLongAt m N r i) :
    ∃ t : Σ n : ℕ, Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i,
      gramNumericCleanStripStepReadData r i t =
        (⟨m+2, Y.val⟩ : Σ n : ℕ, GramNumericLabeledLastRootConfiguration n N r) := by
  unfold gramNumericCleanStripStepReadData
  exact gramNumericStripIndexedSubtypeRead_covers
    (A := fun n => Equiv.Perm (Fin 2) × GramNumericCleanEnabledAt n N r i)
    (B := fun n => GramNumericLabeledLastRootConfiguration n N r) 2
    (fun _ X => GramCleanStateLong
      (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X)))
    (fun n => gramNumericCleanAtLabelEquiv n r i) m Y

private theorem cleanStripRead_covers {m N : ℕ} (r i : Fin N)
    (X : GramNumericLabeledLastRootConfiguration (m+2) N r)
    (hf : ∀ v : GramIntrinsicDamagedVertex X.val.1.1, GramIntrinsicBridgeCore X.val.1.1 v)
    (hl : GramCleanStateLong (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X))) :
    ∃ a : GramNumericCleanStepInput r i,
      gramNumericCleanStripStepRead r i a = (⟨⟨⟨m+2, X⟩, hf⟩, hl⟩ : GramNumericCleanStepOutput r i) := by
  obtain ⟨t, ht⟩ := cleanStripReadData_covers r i (⟨X, hl⟩ : GramNumericCleanLongAt m N r i)
  let a := cleanStripInputOfPayload r i t
  refine ⟨a, ?_⟩
  apply Subtype.ext
  apply GramNumericStripState.ext
  have hd := gramNumericCleanStripStepRead_data r i a
  have hp := congrArg (gramNumericCleanStripStepReadData r i) (cleanStripPayload_inputOf r i t)
  exact hd.trans (hp.trans ht)

theorem gramNumericCleanStripStepRead_surjective {N : ℕ} (r i : Fin N) :
    Function.Surjective (gramNumericCleanStripStepRead r i) := by
  rintro ⟨⟨⟨n, X⟩, hf⟩, hl⟩
  have hn : 2 ≤ n := gramNumericLabeledLong_raw_index
    (gramNumericLabeledNormalize X.val i).val i hl.2.2
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m => exact cleanStripRead_covers r i X hf hl

/-- A genuine dynamic local family equivalence. Its inverse is backed by
the constructed real boundary contraction, never by a raw oracle field. -/
noncomputable def gramNumericCleanStripStepEquiv {N : ℕ} (r i : Fin N) :
    GramNumericCleanStepInput r i ≃ GramNumericCleanStepOutput r i :=
  Equiv.ofBijective (gramNumericCleanStripStepRead r i)
    ⟨gramNumericCleanStripStepRead_injective r i, gramNumericCleanStripStepRead_surjective r i⟩

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_strip_reader` -/

section

/-! # The genuine dirty primitive preserves every numeric label

Only the two-port orientation is new data. Source or target is computed
from the actual active tag. The proper lower word and its full unchanged
Fin N label carrier are transported by the proved scalar all-tag map.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

noncomputable def gramNumericDirtyLastReader {n N : ℕ} (i : Fin N)
    (X : GramNumericLabeledLastRootConfiguration n N i)
    (hf : ∀ v : GramIntrinsicDamagedVertex (gramNumericActiveLastState i X).1.1,
      GramIntrinsicBridgeCore (gramNumericActiveLastState i X).1.1 v)
    (hd : Fin.last n ∈ gramIntrinsicDirtyOriginalEdges (gramNumericActiveLastState i X).1.1)
    (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength (gramNumericActiveLastState i X).1.1
      (gramNumericActiveLastState i X).2.val) (π : Equiv.Perm (Fin 2)) :
    GramNumericLabeledLastRootConfiguration (n+1) N i :=
  let u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n :=
    (π, ⟨gramNumericActiveLastState i X, hf, hd, hl⟩)
  gramNumericLastStateWithLabels i (gramDirtyLastPrimitiveEquiv n u).val
    (X.val.2.trans (gramDirtyLastPrimitiveTags u))
    (gramDirtyLastPrimitiveTags_root u)

section
variable {n N : ℕ} (i : Fin N)
  (X : GramNumericLabeledLastRootConfiguration n N i)
  (hf : ∀ v : GramIntrinsicDamagedVertex (gramNumericActiveLastState i X).1.1,
    GramIntrinsicBridgeCore (gramNumericActiveLastState i X).1.1 v)
  (hd : Fin.last n ∈ gramIntrinsicDirtyOriginalEdges (gramNumericActiveLastState i X).1.1)
  (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength (gramNumericActiveLastState i X).1.1
    (gramNumericActiveLastState i X).2.val) (π : Equiv.Perm (Fin 2))

theorem gramNumericDirtyLastReader_active :
    gramNumericActiveLastState i (gramNumericDirtyLastReader i X hf hd hl π) =
      (gramDirtyLastPrimitiveEquiv n (π, ⟨gramNumericActiveLastState i X, hf, hd, hl⟩)).val :=
  gramNumericActiveLastState_withLabels i
    (gramDirtyLastPrimitiveEquiv n (π, ⟨gramNumericActiveLastState i X, hf, hd, hl⟩)).val
    (X.val.2.trans (gramDirtyLastPrimitiveTags (π, ⟨gramNumericActiveLastState i X, hf, hd, hl⟩)))
    (gramDirtyLastPrimitiveTags_root (π, ⟨gramNumericActiveLastState i X, hf, hd, hl⟩))

theorem gramNumericDirtyLastReader_label (j : Fin N) :
    (gramNumericDirtyLastReader i X hf hd hl π).val.2 j =
      gramDirtyLastPrimitiveTags (π, ⟨gramNumericActiveLastState i X, hf, hd, hl⟩) (X.val.2 j) := rfl

theorem gramNumericDirtyLastReader_all_core :
    ∀ v : GramIntrinsicDamagedVertex (gramNumericDirtyLastReader i X hf hd hl π).val.1.1,
      GramIntrinsicBridgeCore (gramNumericDirtyLastReader i X hf hd hl π).val.1.1 v :=
  (gramDirtyPrimitiveReadState_long (π, ⟨gramNumericActiveLastState i X, hf, hd, hl⟩)).1

theorem gramNumericDirtyLastReader_deficit :
    gramDimensionDeficit (gramNumericDirtyLastReader i X hf hd hl π).val.1.1 =
      gramDimensionDeficit X.val.1.1 :=
  gramDirtyLastPrimitiveEquiv_deficit (π, ⟨gramNumericActiveLastState i X, hf, hd, hl⟩)

theorem gramNumericDirtyLastReader_weight (d m : ℕ) :
    gramMinimalColorWeight (gramNumericDirtyLastReader i X hf hd hl π).val.1 d m =
      ((m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight X.val.1 d m :=
  gramDirtyLastPrimitiveEquiv_weight (π, ⟨gramNumericActiveLastState i X, hf, hd, hl⟩) d m

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_primitive_equiv` -/

section

/-! # Actual independent dirty numeric primitive equivalence

The genuine scalar dirty equivalence and its actual all-tag lift are
identified with exact numeric state presentations. Both inverse laws
therefore preserve the original word and every external Fin N label.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramNumericDirtyEnabledState (n N : ℕ) (i : Fin N) :=
  {X : GramNumericLabeledLastRootConfiguration n N i //
    GramDirtyStateEnabled (gramNumericActiveLastState i X)}

abbrev GramNumericDirtyLongState (n N : ℕ) (i : Fin N) :=
  {X : GramNumericLabeledLastRootConfiguration (n+1) N i //
    GramDirtyStateLong (gramNumericActiveLastState i X)}

abbrev GramDirtyLabeledEnabledRecord (n N : ℕ) (i : Fin N) :=
  Σu : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n,
    NumericRootedLabels (GramIntrinsicTaggedCorePort u.2.val.1.1) i u.2.val.2.val

abbrev GramDirtyLabeledLongState (n N : ℕ) (i : Fin N) :=
  ΣX : GramDirtyLongLastState n,
    NumericRootedLabels (GramIntrinsicTaggedCorePort X.val.1.1) i X.val.2.val

/-- Literal source presentation: the orientation is the sole new symbol. -/
noncomputable def gramNumericDirtyEnabledLabelsEquiv (n : ℕ) {N : ℕ} (i : Fin N) :
    (Equiv.Perm (Fin 2) × GramNumericDirtyEnabledState n N i) ≃
      GramDirtyLabeledEnabledRecord n N i where
  toFun u:=⟨(u.1,⟨gramNumericActiveLastState i u.2.val,u.2.property⟩),⟨u.2.val.val.2,rfl⟩⟩
  invFun u:=
    ⟨u.1.1,⟨gramNumericLastStateWithLabels i u.1.2.val u.2.val u.2.property,
      Eq.mp (congrArg (fun T : GramActualTaggedLastRootConfiguration n=>GramDirtyStateEnabled T)
        (gramNumericActiveLastState_withLabels i u.1.2.val u.2.val u.2.property)).symm
          u.1.2.property⟩⟩
  left_inv u:=by
    rcases u with ⟨π,⟨X,hX⟩⟩
    rfl
  right_inv u:=by
    rcases u with ⟨⟨π,⟨⟨A,⟨z,hz⟩⟩,hY⟩⟩,⟨e,he⟩⟩
    change Fin N ≃ GramIntrinsicTaggedCorePort A.1 at e
    change e i=z at he
    subst z
    rfl

/-- Literal target presentation retains every actual numeric label. -/
noncomputable def gramNumericDirtyLongLabelsEquiv (n : ℕ) {N : ℕ} (i : Fin N) :
    GramNumericDirtyLongState n N i ≃ GramDirtyLabeledLongState n N i where
  toFun X:=⟨⟨gramNumericActiveLastState i X.val,X.property⟩,⟨X.val.val.2,rfl⟩⟩
  invFun X:=⟨gramNumericLastStateWithLabels i X.1.val X.2.val X.2.property,
    Eq.mp (congrArg (fun T : GramActualTaggedLastRootConfiguration (n+1)=>GramDirtyStateLong T)
      (gramNumericActiveLastState_withLabels i X.1.val X.2.val X.2.property)).symm
        X.1.property⟩
  left_inv X:=by
    rcases X with ⟨X,hX⟩
    rfl
  right_inv X:=by
    rcases X with ⟨⟨⟨A,⟨z,hz⟩⟩,hY⟩,⟨e,he⟩⟩
    change Fin N ≃ GramIntrinsicTaggedCorePort A.1 at e
    change e i=z at he
    subst z
    rfl

/-- Both inverse laws are consequences of actual mate restriction and
literal all-tag transport. The external carrier Fin N is fixed. -/
noncomputable def gramNumericDirtyPrimitiveEquiv (n : ℕ) {N : ℕ} (i : Fin N) :
    (Equiv.Perm (Fin 2) × GramNumericDirtyEnabledState n N i) ≃
      GramNumericDirtyLongState n N i :=
  ((gramNumericDirtyEnabledLabelsEquiv n i).trans (gramDirtyLastPrimitiveLabelsEquiv n i)).trans
    (gramNumericDirtyLongLabelsEquiv n i).symm

/-- The forward map is the genuine independent numeric clean reader. -/
theorem gramNumericDirtyPrimitiveEquiv_apply (n : ℕ) {N : ℕ} (i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericDirtyEnabledState n N i) :
    (gramNumericDirtyPrimitiveEquiv n i u).val=
      gramNumericDirtyLastReader i u.2.val u.2.property.1 u.2.property.2.1 u.2.property.2.2 u.1 := rfl


end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_source_counts` -/

section

/-! # Actual original source counts through the independent dirty reader

The genuine source/target choice is read from the actual root side.
Both directions preserve the literal covered count and add one dirty
original edge. The same equalities hold with every external numeric
label retained; no count array or scheme exponent is supplied.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramDirtyLastPrimitiveEquiv_covered_card {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n) :
    (gramIntrinsicCoveredEdges (gramDirtyLastPrimitiveEquiv n u).val.1.1).card=
      (gramIntrinsicCoveredEdges u.2.val.1.1).card := by
  let count : GramActualTaggedLastRootConfiguration (n+1)→ℕ :=
    fun Z=>(gramIntrinsicCoveredEdges Z.1.1).card
  by_cases h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0
  · exact (congrArg count (gramDirtyLastPrimitive_source_state u h)).symm.trans
      (gramDirtyLastSourceStateReader_covered_card u.2.val u.2.property.2.1 u.2.property.2.2 u.1)
  · exact (congrArg count (gramDirtyLastPrimitive_target_state u h)).symm.trans
      (gramDirtyLastStateReader_covered_card u.2.val u.2.property.2.1 u.2.property.2.2 u.1)

 theorem gramDirtyLastPrimitiveEquiv_dirty_card {n : ℕ}
    (u : Equiv.Perm (Fin 2) × GramDirtyEnabledLastState n) :
    (gramIntrinsicDirtyOriginalEdges (gramDirtyLastPrimitiveEquiv n u).val.1.1).card=
      (gramIntrinsicDirtyOriginalEdges u.2.val.1.1).card+1 := by
  let count : GramActualTaggedLastRootConfiguration (n+1)→ℕ :=
    fun Z=>(gramIntrinsicDirtyOriginalEdges Z.1.1).card
  by_cases h : (gramIntrinsicTaggedCorePort_original u.2.val.2.val).2=0
  · exact (congrArg count (gramDirtyLastPrimitive_source_state u h)).symm.trans
      (gramDirtyLastSourceStateReader_dirty_card u.2.val u.2.property.2.1 u.2.property.2.2 u.1)
  · exact (congrArg count (gramDirtyLastPrimitive_target_state u h)).symm.trans
      (gramDirtyLastStateReader_dirty_card u.2.val u.2.property.2.1 u.2.property.2.2 u.1)

section Numeric
variable {n N : ℕ} (i : Fin N)
  (X : GramNumericLabeledLastRootConfiguration n N i)
  (hf : ∀v : GramIntrinsicDamagedVertex (gramNumericActiveLastState i X).1.1,
    GramIntrinsicBridgeCore (gramNumericActiveLastState i X).1.1 v)
  (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramNumericActiveLastState i X).1.1)
  (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength (gramNumericActiveLastState i X).1.1
    (gramNumericActiveLastState i X).2.val)
  (π : Equiv.Perm (Fin 2))

 theorem gramNumericDirtyLastReader_covered_card :
    (gramIntrinsicCoveredEdges (gramNumericDirtyLastReader i X hf hd hl π).val.1.1).card=
      (gramIntrinsicCoveredEdges X.val.1.1).card :=
  gramDirtyLastPrimitiveEquiv_covered_card
    (π, (⟨gramNumericActiveLastState i X,hf,hd,hl⟩ : GramDirtyEnabledLastState n))

 theorem gramNumericDirtyLastReader_dirty_card :
    (gramIntrinsicDirtyOriginalEdges (gramNumericDirtyLastReader i X hf hd hl π).val.1.1).card=
      (gramIntrinsicDirtyOriginalEdges X.val.1.1).card+1 :=
  gramDirtyLastPrimitiveEquiv_dirty_card
    (π, (⟨gramNumericActiveLastState i X,hf,hd,hl⟩ : GramDirtyEnabledLastState n))

end Numeric
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_strip_units` -/

section

/-! # One genuine dirty primitive adds one scheduled unit

Every external label retains its actual least component representative,
status and numeric base. The selected true component gains one unit.
Gating the complete normal form by its least label changes precisely the
active representative's entry and increases the real total by one.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

section
variable {n N : ℕ} (i : Fin N)
  (X : GramNumericLabeledLastRootConfiguration n N i)
  (hf : ∀v : GramIntrinsicDamagedVertex (gramNumericActiveLastState i X).1.1,
    GramIntrinsicBridgeCore (gramNumericActiveLastState i X).1.1 v)
  (hd : Fin.last n∈gramIntrinsicDirtyOriginalEdges (gramNumericActiveLastState i X).1.1)
  (hl : 2 < gramIntrinsicTaggedCorePortPhysicalLength (gramNumericActiveLastState i X).1.1
    (gramNumericActiveLastState i X).2.val)
  (π : Equiv.Perm (Fin 2))
local notation "S" => gramNumericActiveLastState i X
local notation "U" => Prod.mk π (Subtype.mk S (And.intro hf (And.intro hd hl)) : GramDirtyEnabledLastState n)
local notation "Y" => gramNumericDirtyLastReader i X hf hd hl π
local notation "E" => gramDirtyLastPrimitiveTags U
local notation "C" => gramDirtyLastPrimitiveSegments U

theorem gramNumericDirtyLastReader_representative (j : Fin N) :
    gramNumericLabeledRepresentative (Y).val j=gramNumericLabeledRepresentative X.val j := by
  unfold gramNumericLabeledRepresentative
  exact finiteLabelSegmentRepresentative_transport X.val.2 E C
    (gramIntrinsicTaggedCorePortSegment X.val.1.1)
    (gramIntrinsicTaggedCorePortSegment (Y).val.1.1)
    (gramIntrinsicTaggedCorePortSegment_surjective X.val.1.1 X.val.1.2.val (by omega)
      ⟨(X.val.2 j).1.val,(X.val.2 j).1.property⟩)
    (gramDirtyLastPrimitiveTags_segment U) j

theorem gramNumericDirtyLastReader_label_dirty_iff (j : Fin N) :
    (gramIntrinsicTaggedCorePort_original ((Y).val.2 j)).1∈gramIntrinsicDirtyOriginalEdges (Y).val.1.1 ↔
      (gramIntrinsicTaggedCorePort_original (X.val.2 j)).1∈gramIntrinsicDirtyOriginalEdges X.val.1.1 :=
  gramDirtyLastPrimitiveTags_dirty_iff U (X.val.2 j)

theorem gramNumericDirtyLastReader_label_clean_iff (j : Fin N) :
    (gramIntrinsicTaggedCorePort_original ((Y).val.2 j)).1∈gramIntrinsicCoveredEdges (Y).val.1.1 ↔
      (gramIntrinsicTaggedCorePort_original (X.val.2 j)).1∈gramIntrinsicCoveredEdges X.val.1.1 := by
  have h := gramNumericDirtyLastReader_label_dirty_iff i X hf hd hl π j
  simpa only [gramIntrinsicDirtyOriginalEdges,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not]
    using not_congr h

theorem gramNumericDirtyLastReader_segment_dirty_iff (j : Fin N) :
    gramIntrinsicSegmentIsDirty (Y).val.1.1 (Y).val.1.2.val
      (gramIntrinsicTaggedCorePortSegment (Y).val.1.1 ((Y).val.2 j)) ↔
      gramIntrinsicSegmentIsDirty X.val.1.1 X.val.1.2.val
        (gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j)) := by
  have hn := gramDirtyLastPrimitiveTags_segment U (X.val.2 j)
  have hk := gramDirtyLastPrimitiveSegmentIsDirty_iff U
    (gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j))
  exact (Iff.of_eq (congrArg (fun c=>gramIntrinsicSegmentIsDirty (Y).val.1.1 (Y).val.1.2.val c) hn)).trans hk

theorem gramNumericDirtyLastReader_stripLength_other (j : Fin N)
    (hne : gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i)≠
      gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j)) :
    gramNumericLabeledStripLength (Y).val j=gramNumericLabeledStripLength X.val j :=
  gramDirtyLastPrimitiveTag_normalForm_other U (X.val.2 j) hne

theorem gramNumericDirtyLastReader_stripLength_selected (j : Fin N)
    (hC : gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i)=
      gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j)) :
    (gramNumericLabeledStripLength (Y).val j).base=(gramNumericLabeledStripLength X.val j).base ∧
      (gramNumericLabeledStripLength (Y).val j).units=(gramNumericLabeledStripLength X.val j).units+1 :=
  gramDirtyLastPrimitiveTag_normalForm_selected U (X.val.2 j) hC

theorem gramNumericDirtyLastReader_stripBase (j : Fin N) :
    (gramNumericLabeledStripLength (Y).val j).base=(gramNumericLabeledStripLength X.val j).base := by
  by_cases hC : gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i)=
      gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j)
  · exact (gramNumericDirtyLastReader_stripLength_selected i X hf hd hl π j hC).1
  · exact congrArg GramCanonicalStripLength.base
      (gramNumericDirtyLastReader_stripLength_other i X hf hd hl π j hC)

theorem gramNumericDirtyLastReader_stripUnits (j : Fin N)
    (hri : gramNumericLabeledRepresentative X.val i=i) :
    gramNumericLabeledStripUnits (Y).val j=
      gramNumericLabeledStripUnits X.val j+if i=j then 1 else 0 := by
  unfold gramNumericLabeledStripUnits
  simp only [gramNumericDirtyLastReader_representative]
  by_cases hj : gramNumericLabeledRepresentative X.val j=j
  · rw [ite_eq_left hj,ite_eq_left hj]
    by_cases hij : i=j
    · subst j
      rw [(gramNumericDirtyLastReader_stripLength_selected i X hf hd hl π i rfl).2,ite_eq_left rfl]
    · have hne : gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 i)≠
          gramIntrinsicTaggedCorePortSegment X.val.1.1 (X.val.2 j) := by
        intro hC
        have hr : gramNumericLabeledRepresentative X.val i=gramNumericLabeledRepresentative X.val j :=
          (gramNumericLabeledRepresentative_eq_iff_segment_eq X.val i j).mpr hC
        rw [hri,hj] at hr
        exact hij hr
      have hunit := congrArg GramCanonicalStripLength.units
        (gramNumericDirtyLastReader_stripLength_other i X hf hd hl π j hne)
      simpa only [ite_eq_right hij,Nat.add_zero] using hunit
  · rw [ite_eq_right hj,ite_eq_right hj]
    have hij : i≠j := by intro h;subst j;exact hj hri
    rw [ite_eq_right hij]

theorem gramNumericDirtyLastReader_totalStripUnits
    (hri : gramNumericLabeledRepresentative X.val i=i) :
    gramNumericLabeledTotalStripUnits (Y).val=gramNumericLabeledTotalStripUnits X.val+1 := by
  unfold gramNumericLabeledTotalStripUnits
  simp_rw [gramNumericDirtyLastReader_stripUnits i X hf hd hl π _ hri]
  rw [Finset.sum_add_distrib]
  simp

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_at_label_equiv` -/

section

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramNumericDirtyEnabledAt (n N : ℕ) (r i : Fin N) :=
  {X : GramNumericLabeledLastRootConfiguration n N r //
    GramDirtyStateEnabled
      (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X))}

abbrev GramNumericDirtyLongAt (n N : ℕ) (r i : Fin N) :=
  {X : GramNumericLabeledLastRootConfiguration (n+1) N r //
    GramDirtyStateLong
      (gramNumericActiveLastState i (gramNumericLabeledRerootEquiv r i X))}

noncomputable def gramNumericDirtyAtLabelEquiv (n : ℕ) {N : ℕ} (r i : Fin N) :
    (Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i) ≃
      GramNumericDirtyLongAt n N r i :=
  ((Equiv.prodCongr (Equiv.refl (Equiv.Perm (Fin 2)))
      (gramNumericActivePredicateRerootEquiv r i GramDirtyStateEnabled)).trans
    (gramNumericDirtyPrimitiveEquiv n i)).trans
      (gramNumericActivePredicateRerootEquiv r i GramDirtyStateLong).symm

theorem gramNumericDirtyAtLabelEquiv_apply (n : ℕ) {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i) :
    (gramNumericDirtyAtLabelEquiv n r i u).val =
      gramNumericLabeledNormalize
        (gramNumericDirtyLastReader i (gramNumericLabeledNormalize u.2.val.val i)
          u.2.property.1 u.2.property.2.1 u.2.property.2.2 u.1).val r := by
  exact congrArg
    (fun Y : GramNumericLabeledLastRootConfiguration (n+1) N i =>
      gramNumericLabeledNormalize Y.val r)
    (gramNumericDirtyPrimitiveEquiv_apply n i
      (u.1, ⟨gramNumericLabeledRerootEquiv r i u.2.val, u.2.property⟩))

theorem gramNumericDirtyAtLabelEquiv_all_core (n : ℕ) {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i) :
    ∀ v : GramIntrinsicDamagedVertex (gramNumericDirtyAtLabelEquiv n r i u).val.val.1.1,
      GramIntrinsicBridgeCore (gramNumericDirtyAtLabelEquiv n r i u).val.val.1.1 v :=
  gramNumericLabeledNormalize_all_core _ r (gramNumericDirtyLastReader_all_core i
    (gramNumericLabeledNormalize u.2.val.val i) u.2.property.1 u.2.property.2.1
      u.2.property.2.2 u.1)

theorem gramNumericDirtyAtLabelEquiv_deficit (n : ℕ) {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i) :
    gramDimensionDeficit (gramNumericDirtyAtLabelEquiv n r i u).val.val.1.1 =
      gramDimensionDeficit u.2.val.val.1.1 := by
  have hread := gramNumericDirtyLastReader_deficit i
    (gramNumericLabeledNormalize u.2.val.val i) u.2.property.1 u.2.property.2.1
      u.2.property.2.2 u.1
  have hnorm := gramNumericLabeledNormalize_deficit
    (gramNumericDirtyLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.2.property.2.2 u.1).val r
  have hstart := gramNumericLabeledNormalize_deficit u.2.val.val i
  exact (congrArg (fun Y : GramNumericLabeledLastRootConfiguration (n+1) N r =>
    gramDimensionDeficit Y.val.1.1) (gramNumericDirtyAtLabelEquiv_apply n r i u)).trans
      (hnorm.trans (hread.trans hstart))

theorem gramNumericDirtyAtLabelEquiv_totalStripUnits (n : ℕ) {N : ℕ} (r i : Fin N)
    (u : Equiv.Perm (Fin 2) × GramNumericDirtyEnabledAt n N r i)
    (hri : gramNumericLabeledRepresentative u.2.val.val i = i) :
    gramNumericLabeledTotalStripUnits (gramNumericDirtyAtLabelEquiv n r i u).val.val =
      gramNumericLabeledTotalStripUnits u.2.val.val + 1 := by
  have hr : gramNumericLabeledRepresentative (gramNumericLabeledNormalize u.2.val.val i).val i = i :=
    (gramNumericLabeledNormalize_representative u.2.val.val i i).trans hri
  have ht := gramNumericDirtyLastReader_totalStripUnits i
    (gramNumericLabeledNormalize u.2.val.val i) u.2.property.1 u.2.property.2.1
      u.2.property.2.2 u.1 hr
  have hn := gramNumericLabeledNormalize_totalStripUnits
    (gramNumericDirtyLastReader i (gramNumericLabeledNormalize u.2.val.val i)
      u.2.property.1 u.2.property.2.1 u.2.property.2.2 u.1).val r
  have hs := gramNumericLabeledNormalize_totalStripUnits u.2.val.val i
  exact (congrArg (fun Y : GramNumericLabeledLastRootConfiguration (n+1) N r =>
    gramNumericLabeledTotalStripUnits Y.val) (gramNumericDirtyAtLabelEquiv_apply n r i u)).trans
      (hn.trans (ht.trans (congrArg (fun a : ℕ => a+1) hs)))

theorem gramNumericDirtyEnabledAt_all_core {n N : ℕ} (r i : Fin N)
    (X : GramNumericDirtyEnabledAt n N r i) :
    ∀ v : GramIntrinsicDamagedVertex X.val.val.1.1,
      GramIntrinsicBridgeCore X.val.val.1.1 v := by
  have hb := gramNumericLabeledNormalize_all_core
    (gramNumericLabeledRerootEquiv r i X.val).val r X.property.1
  have he := (gramNumericLabeledRerootEquiv r i).symm_apply_apply X.val
  change (∀ v : GramIntrinsicDamagedVertex
      ((gramNumericLabeledRerootEquiv r i).symm
        (gramNumericLabeledRerootEquiv r i X.val)).val.1.1,
    GramIntrinsicBridgeCore
      ((gramNumericLabeledRerootEquiv r i).symm
        (gramNumericLabeledRerootEquiv r i X.val)).val.1.1 v) at hb
  exact Eq.mp (congrArg (fun Y : GramNumericLabeledLastRootConfiguration n N r =>
    ∀ v : GramIntrinsicDamagedVertex Y.val.1.1, GramIntrinsicBridgeCore Y.val.1.1 v) he) hb

end EllipsoidFitting.Graph.CompressedLiftGram

end
