import graph.offdiag.gram.last.tagged
import graph.offdiag.gram.tagged.short_core_mass
import graph.offdiag.gram.normalization_mark_maps
import graph.finite.label.single_class_merge
import graph.offdiag.gram.intrinsic.segment
import Mathlib.Data.Set.Finite.List

/-! # Independent actual terminal cores and orientation streams

A terminal is a genuine short all-core word, its original last-rooted
attachment tag and ALL root-fixed labels. Every actual segment has one
computed minimum-label representative. Only that representative can carry
an orientation list; lengths one and two are genuinely frozen. No mask,
chart, cyclic address, reconstruction map or family bijection is assumed.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramActualLabeledAllCoreConfiguration (δ n : ℕ) :=
  {X : GramActualLabeledLastRootConfiguration n //
    (∀v : GramIntrinsicDamagedVertex X.1.1.1,GramIntrinsicBridgeCore X.1.1.1 v) ∧
      (gramDimensionDeficit X.1.1.1).toNat=δ}

noncomputable instance gramActualLabeledAllCoreConfigurationFintype (δ n : ℕ) :
    Fintype (GramActualLabeledAllCoreConfiguration δ n):=inferInstance

abbrev GramActualLabeledShortCoreScheme (δ : ℕ) :=
  Σ S : {S : GramActualTaggedShortCoreScheme δ //
    (gramIntrinsicTaggedCorePort_original S.2).1.val+1=S.1.1.val},
      RootFixedFiniteLabels (GramIntrinsicTaggedCorePort S.val.1.2.val.1) S.val.2

noncomputable instance gramActualLabeledShortCoreSchemeFintype (δ : ℕ) :
    Fintype (GramActualLabeledShortCoreScheme δ):=
  inferInstanceAs (Fintype (Σ S : {S : GramActualTaggedShortCoreScheme δ //
    (gramIntrinsicTaggedCorePort_original S.2).1.val+1=S.1.1.val},
      RootFixedFiniteLabels (GramIntrinsicTaggedCorePort S.val.1.2.val.1) S.val.2))

namespace GramActualLabeledShortCoreScheme
variable {δ : ℕ} (S : GramActualLabeledShortCoreScheme δ)
abbrev core : GramActualShortCoreScheme δ:=S.1.val.1
abbrev pattern : GramWickPattern S.core.1.val:=S.core.2.val.1
abbrev pairing : GramPatternPairing S.pattern:=S.core.2.val.2.val
abbrev root : GramIntrinsicTaggedCorePort S.pattern:=S.1.val.2
abbrev labels : RootFixedFiniteLabels (GramIntrinsicTaggedCorePort S.pattern) S.root:=S.2
abbrev Label:=Fin (Nat.card (GramIntrinsicTaggedCorePort S.pattern))

theorem length_pos : 0 < S.core.1.val:=S.core.2.property.1

theorem attachments_nonempty : (gramIntrinsicCoreAttachments S.pattern).Nonempty:=
  S.core.2.property.2.2.1

noncomputable def segment (i : S.Label) : GramIntrinsicCoreSegmentClass S.pattern:=
  gramIntrinsicTaggedCorePortSegment S.pattern (S.labels.val i)

noncomputable def representative (i : S.Label) : S.Label:=
  finiteLabelSegmentRepresentative S.labels.val (gramIntrinsicTaggedCorePortSegment S.pattern)
    (gramIntrinsicTaggedCorePortSegment_surjective S.pattern S.pairing S.length_pos S.attachments_nonempty) i

noncomputable def dirty (i : S.Label) : Prop:=
  gramIntrinsicSegmentIsDirty S.pattern S.pairing (S.segment i)

noncomputable def frozen (i : S.Label) : Prop:=
  Nat.card (GramIntrinsicSegmentPhysicalEdge S.pattern (S.segment i)) ≤ 2

end GramActualLabeledShortCoreScheme

structure GramActualLabeledStripStreams {δ : ℕ} (S : GramActualLabeledShortCoreScheme δ) where
  orientations : S.Label→ List (Equiv.Perm (Fin 2))
  nonrepresentative_empty : ∀ i,S.representative i≠i → orientations i=[]
  frozen_empty : ∀ i,S.frozen i → orientations i=[]

namespace GramActualLabeledStripStreams
variable {δ : ℕ} {S : GramActualLabeledShortCoreScheme δ}

@[ext] theorem ext {u v : GramActualLabeledStripStreams S}
    (h : ∀ i,u.orientations i=v.orientations i) : u=v := by
  cases u with
  | mk a ha hb=>
    cases v with
    | mk c hc hd=>
      have he : a=c:=funext h
      cases he
      rfl

noncomputable def cleanUnits (u : GramActualLabeledStripStreams S) : ℕ:=
  ∑i : S.Label,if S.dirty i then 0 else (u.orientations i).length

noncomputable def dirtyUnits (u : GramActualLabeledStripStreams S) : ℕ:=
  ∑i : S.Label,if S.dirty i then (u.orientations i).length else 0

noncomputable def units (u : GramActualLabeledStripStreams S) : ℕ:=
  ∑i : S.Label,(u.orientations i).length

noncomputable def degree (u : GramActualLabeledStripStreams S) : ℕ:=
  S.core.1.val+2*u.cleanUnits+u.dirtyUnits

theorem cleanUnits_add_dirtyUnits (u : GramActualLabeledStripStreams S) :
    u.cleanUnits+u.dirtyUnits=u.units := by
  unfold cleanUnits dirtyUnits units
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:S.dirty i <;> simp only [h,ite_true,ite_false,zero_add,add_zero]

theorem units_le_degree (u : GramActualLabeledStripStreams S) : u.units ≤ u.degree := by
  have h:=u.cleanUnits_add_dirtyUnits
  unfold degree
  omega

theorem orientation_length_le_degree (u : GramActualLabeledStripStreams S) (i : S.Label) :
    (u.orientations i).length ≤ u.degree := by
  have hi : (u.orientations i).length ≤ u.units := by
    change (u.orientations i).length ≤ ∑j : S.Label,(u.orientations j).length
    exact Finset.single_le_sum (fun j _=>Nat.zero_le ((u.orientations j).length)) (Finset.mem_univ i)
  exact hi.trans u.units_le_degree

end GramActualLabeledStripStreams

abbrev GramActualLabeledStripStreamsAt {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (k : ℕ) :=
  {u : GramActualLabeledStripStreams S // u.degree=k}

noncomputable instance gramActualLabeledStripStreamsAtFintype {δ : ℕ}
    (S : GramActualLabeledShortCoreScheme δ) (k : ℕ) :
    Fintype (GramActualLabeledStripStreamsAt S k) := by
  letI : Fintype S.Label:=inferInstance
  letI : Fintype {l : List (Equiv.Perm (Fin 2)) // l.length ≤ k}:=
    (List.finite_length_le (Equiv.Perm (Fin 2)) k).fintype
  letI : Fintype (S.Label→{l : List (Equiv.Perm (Fin 2)) // l.length ≤ k}):=inferInstance
  let enc : GramActualLabeledStripStreamsAt S k→
      (S.Label→{l : List (Equiv.Perm (Fin 2)) // l.length ≤ k}):=fun u i=>
    ⟨u.val.orientations i,(u.val.orientation_length_le_degree i).trans_eq u.property⟩
  have hinj : Function.Injective enc:=by
    intro u v h
    apply Subtype.ext
    apply GramActualLabeledStripStreams.ext
    intro i
    exact congrArg Subtype.val (congrFun h i)
  letI : Finite (GramActualLabeledStripStreamsAt S k):=Finite.of_injective enc hinj
  exact Fintype.ofFinite _

abbrev GramActualLabeledStripFamilyAt (δ k : ℕ) :=
  Σ S : GramActualLabeledShortCoreScheme δ,GramActualLabeledStripStreamsAt S k

noncomputable instance gramActualLabeledStripFamilyAtFintype (δ k : ℕ) :
    Fintype (GramActualLabeledStripFamilyAt δ k):=
  inferInstanceAs (Fintype (Σ S : GramActualLabeledShortCoreScheme δ,
    GramActualLabeledStripStreamsAt S k))

end EllipsoidFitting.Graph.CompressedLiftGram
