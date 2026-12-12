import graph.core.bounded_metadata
import graph.varying.word
import graph.core.prefix

/-!
# Metadata polynomial bound

This module collects the following parts, each in its own section:

- `raw_metadata_pool`: One finite raw metadata pool for all tree words
- `raw_graph_records`: Literal sparse graph records and their proved lookup/reconstruction
- `raw_local_cut`: Raw local cut support with no dependence of its alphabet on tree values
- `raw_metadata`: Actual universal raw metadata encoding
- `raw_metadata_faithful`: Proved faithfulness and raw seed lookup of universal metadata
- `metadata_polynomial_bound`: A single polynomial base for all actual raw metadata
-/

/-! ## `raw_metadata_pool` -/

section

/-!
# One finite raw metadata pool for all tree words

All address types and sparse graph alphabets depend only on k, Dv and the
literal sparse support budgets. Tree values never occur in these types.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev BoundedRawRow (k Dv : ℕ) := Fin k × Fin Dv
abbrev BoundedRawCircleNode (k Dv : ℕ) := (Fin k × Fin Dv) ⊕ Fin k
abbrev BoundedRawLocalVertex (k Dv : ℕ) := Fin k × (Fin Dv ⊕ Fin Dv)
abbrev RawPhysicalCircle (k : ℕ) := (Fin k × ℕ) ⊕ Fin k

def boundedRawRowValue {k Dv : ℕ} (b : BoundedRawRow k Dv) : Fin k × ℕ := (b.1,b.2.val)

def rawPhysicalCircle {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :
    CircleNode ts → RawPhysicalCircle k
  | .inl a => .inl (a.val.1,a.val.2.val)
  | .inr i => .inr i

def boundedRawCircleValue {k Dv : ℕ} : BoundedRawCircleNode k Dv → RawPhysicalCircle k
  | .inl a => .inl (a.1,a.2.val)
  | .inr i => .inr i

def boundedRawLocalVertexValue {k Dv : ℕ} (v : BoundedRawLocalVertex k Dv) :
    Fin k × (ℕ ⊕ ℕ) := (v.1,Sum.map Fin.val Fin.val v.2)

def actualBoundedRawRow {k Dv : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv) (b : SquareOccurrence (Shapes ts)) :
    BoundedRawRow k Dv := (b.1,⟨b.2.val,lt_of_lt_of_le b.2.isLt
      ((Nat.le_add_right _ _).trans (hsize b.1))⟩)

def actualBoundedRawCircle {k Dv : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv) : CircleNode ts → BoundedRawCircleNode k Dv
  | .inl a => .inl (a.val.1,⟨a.val.2.val,lt_of_lt_of_le a.val.2.isLt
      ((Nat.le_add_left _ _).trans (hsize a.val.1))⟩)
  | .inr i => .inr i

theorem actualBoundedRawRow_injective {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv) :
    Function.Injective (actualBoundedRawRow ts hsize) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hi : i = j := congrArg Prod.fst h
  subst j
  have hab : a = b := Fin.ext (congrArg (fun z : BoundedRawRow k Dv => z.2.val) h)
  subst b
  rfl

theorem rawPhysicalCircle_injective {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :
    Function.Injective (rawPhysicalCircle ts) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      rcases a with ⟨⟨i,c⟩,ha⟩
      rcases b with ⟨⟨j,e⟩,hb⟩
      have hpair := Sum.inl.inj h
      have hi : i = j := congrArg Prod.fst hpair
      subst j
      have hc : c = e := Fin.ext (congrArg Prod.snd hpair)
      subst e
      rfl
    | inr i =>
      change (Sum.inl (a.val.1,a.val.2.val) : RawPhysicalCircle k) = .inr i at h
      cases h
  | inr i =>
    cases b with
    | inl b =>
      change (Sum.inr i : RawPhysicalCircle k) = .inl (b.val.1,b.val.2.val) at h
      cases h
    | inr j => exact congrArg Sum.inr (Sum.inr.inj h)

@[simp] theorem actualBoundedRawCircle_value {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    (x : CircleNode ts) : boundedRawCircleValue (actualBoundedRawCircle ts hsize x) =
      rawPhysicalCircle ts x := by cases x <;> rfl

theorem actualBoundedRawCircle_injective {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv) :
    Function.Injective (actualBoundedRawCircle ts hsize) := by
  intro a b h
  apply rawPhysicalCircle_injective ts
  simpa only [actualBoundedRawCircle_value] using congrArg boundedRawCircleValue h

abbrev UniversalRawMetadataAlphabet (k Dv e c r : ℕ) :=
  BoundedExceptionalSubset (BoundedRawRow k Dv × BoundedRawRow k Dv) e ×
    BoundedExceptionalSubset (BoundedRawSlot k Dv × BoundedRawSlot k Dv) (4*e) ×
    BoundedExceptionalSubset (BoundedRawCircleNode k Dv × BoundedRawCircleNode k Dv) c ×
    BoundedExceptionalSubset (BoundedRawLocalVertex k Dv) (e+2*c) ×
    BoundedExceptionalSubset (BoundedRawSlot k Dv × BoundedRawSlot k Dv) r

/-- A uniform polynomial pool with an exponent linear in the sparse budgets.
The extra local-cut support makes prefix-cut lookup independent of all trees. -/
theorem universalRawMetadataAlphabet_card_le (k Dv e c r : ℕ) :
    Nat.card (UniversalRawMetadataAlphabet k Dv e c r) ≤
      ((k*Dv)^2+1)^e * ((2*k*Dv^2)^2+1)^(4*e) *
        ((k*Dv+k)^2+1)^c * (2*k*Dv+1)^(e+2*c) * ((2*k*Dv^2)^2+1)^r := by
  have hrow : Fintype.card (BoundedRawRow k Dv × BoundedRawRow k Dv) = (k*Dv)^2 := by
    simp only [BoundedRawRow,Fintype.card_prod,Fintype.card_fin]
    ring
  have hslot : Fintype.card (BoundedRawSlot k Dv × BoundedRawSlot k Dv) = (2*k*Dv^2)^2 := by
    have hs := boundedRawSlot_card k Dv
    rw [Nat.card_eq_fintype_card] at hs
    rw [Fintype.card_prod,hs]
    ring
  have hcircle : Fintype.card (BoundedRawCircleNode k Dv × BoundedRawCircleNode k Dv) =
      (k*Dv+k)^2 := by
    simp only [BoundedRawCircleNode,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    ring
  have hlocal : Fintype.card (BoundedRawLocalVertex k Dv) = 2*k*Dv := by
    simp only [BoundedRawLocalVertex,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
    ring
  have h1 := card_boundedExceptionalSubset_le
    (α := BoundedRawRow k Dv × BoundedRawRow k Dv) e
  have h2 := card_boundedExceptionalSubset_le
    (α := BoundedRawSlot k Dv × BoundedRawSlot k Dv) (4*e)
  have h3 := card_boundedExceptionalSubset_le
    (α := BoundedRawCircleNode k Dv × BoundedRawCircleNode k Dv) c
  have h4 := card_boundedExceptionalSubset_le (α := BoundedRawLocalVertex k Dv) (e+2*c)
  have h5 := card_boundedExceptionalSubset_le
    (α := BoundedRawSlot k Dv × BoundedRawSlot k Dv) r
  rw [hrow] at h1
  rw [hslot] at h2 h5
  rw [hcircle] at h3
  rw [hlocal] at h4
  simp only [UniversalRawMetadataAlphabet,Nat.card_prod]
  exact (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 (Nat.mul_le_mul h3 (Nat.mul_le_mul h4 h5)))).trans_eq
    (by ring)

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `raw_graph_records` -/

section

/-! # Literal sparse graph records and their proved lookup/reconstruction -/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

noncomputable def sparseFunctionGraph {α β A B : Type*} [DecidableEq A] [DecidableEq B]
    (S : Finset α) (f : S → β) (ca : α → A) (cb : β → B) : Finset (A × B) :=
  Finset.univ.image (fun a : S => (ca a.val,cb (f a)))

theorem sparseFunctionGraph_card_le {α β A B : Type*} [DecidableEq A] [DecidableEq B]
    (S : Finset α) (f : S → β) (ca : α → A) (cb : β → B) :
    (sparseFunctionGraph S f ca cb).card ≤ S.card := by
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ,Fintype.card_coe])

theorem sparseFunctionGraph_domain {α β A B : Type*} [DecidableEq A] [DecidableEq B]
    (S : Finset α) (f : S → β) (ca : α → A) (cb : β → B) :
    (sparseFunctionGraph S f ca cb).image Prod.fst = S.image ca := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hp
    exact Finset.mem_image.mpr ⟨a.val,a.property,congrArg Prod.fst ha⟩
  · intro hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨(ca a,cb (f ⟨a,ha⟩)),
      Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,rfl⟩,rfl⟩

/-- A finite support and one reference per source are recovered from their
literal graph whenever the ambient source and target codes are injective. -/
theorem sparseFunctionGraph_record_injective {α β A B : Type*}
    [DecidableEq α] [DecidableEq A] [DecidableEq B]
    (ca : α → A) (cb : β → B) (ha : Function.Injective ca) (hb : Function.Injective cb) :
    Function.Injective (fun R : Σ S : Finset α, S → β => sparseFunctionGraph R.1 R.2 ca cb) := by
  rintro ⟨S,f⟩ ⟨T,g⟩ h
  have hdom := congrArg (fun G : Finset (A × B) => G.image Prod.fst) h
  rw [sparseFunctionGraph_domain,sparseFunctionGraph_domain] at hdom
  have hST : S = T := Finset.image_injective ha hdom
  subst T
  change sparseFunctionGraph S f ca cb = sparseFunctionGraph S g ca cb at h
  apply congrArg (fun f : S → β => (⟨S,f⟩ : Σ E : Finset α, E → β))
  funext a
  have hm : (ca a.val,cb (f a)) ∈ sparseFunctionGraph S f ca cb :=
    Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  rw [h] at hm
  obtain ⟨b,_,he⟩ := Finset.mem_image.mp hm
  have hba : b = a := Subtype.ext (ha (congrArg Prod.fst he))
  subst b
  exact hb (congrArg Prod.snd he).symm

/-- Across different domains, equal sparse graphs and a common source
address derive its target address. No equality of target values is assumed. -/
theorem sparseFunctionGraph_target_eq {α β α' β' A B : Type*}
    [DecidableEq A] [DecidableEq B]
    (S : Finset α) (T : Finset α') (f : S → β) (g : T → β')
    (ca : α → A) (cb : β → B) (da : α' → A) (db : β' → B)
    (hda : Function.Injective da)
    (hG : sparseFunctionGraph S f ca cb = sparseFunctionGraph T g da db)
    (a : S) (b : T) (hab : ca a.val = da b.val) : cb (f a) = db (g b) := by
  have hm : (ca a.val,cb (f a)) ∈ sparseFunctionGraph S f ca cb :=
    Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  rw [hG] at hm
  obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hm
  have hcb : c = b := Subtype.ext (hda ((congrArg Prod.fst hc).trans hab))
  subst c
  exact (congrArg Prod.snd hc).symm

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `raw_local_cut` -/

section

/-!
# Raw local cut support with no dependence of its alphabet on tree values

Each exceptional row appears once locally. A physical cut circle has at
most two local occurrences, because it has exactly two original Fourier
slots and every local coordinate column has a nonempty slot fiber.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

abbrev LocalVertexOccurrence {k : ℕ} (ts : Fin k → Quantitative.DerivationTree) :=
  SquareOccurrence (Shapes ts) ⊕ CircleOccurrence (Shapes ts)

noncomputable def circleCutPreimage {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (C : Finset (CircleNode ts)) :
    Finset (CircleOccurrence (Shapes ts)) := Finset.univ.filter (fun a => occurrenceNode ts a ∈ C)

private theorem columnSlot_nonempty {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (a : CircleOccurrence (Shapes ts)) :
    Nonempty (ColumnSlot ts a) := by
  have hcard := columnSlot_card ts a
  have hpos : 0 < Nat.card (ColumnSlot ts a) := by rw [hcard]; split_ifs <;> decide
  rw [Nat.card_eq_fintype_card] at hpos
  exact Fintype.card_pos_iff.mp hpos

theorem circleCutPreimage_card_le_twice {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (C : Finset (CircleNode ts)) :
    (circleCutPreimage ts C).card ≤ 2*C.card := by
  let f : circleCutPreimage ts C → Σ x : C, CircleSlotFiber ts x.val := fun a =>
    ⟨⟨occurrenceNode ts a.val,(Finset.mem_filter.mp a.property).2⟩,
      ⟨⟨a.val,rfl⟩,Classical.choice (columnSlot_nonempty ts a.val)⟩⟩
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    exact congrArg (fun z : Σ x : C, CircleSlotFiber ts x.val => z.2.1.val) he
  calc
    _ = Nat.card (circleCutPreimage ts C) := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _ ≤ Nat.card (Σ x : C, CircleSlotFiber ts x.val) := Nat.card_le_card_of_injective f hi
    _ = ∑ x : C, Nat.card (CircleSlotFiber ts x.val) := Nat.card_sigma
    _ = ∑ _x : C, 2 := Finset.sum_congr rfl (fun x _ => circleSlotFiber_card ts x.val)
    _ = _ := by simp [Nat.mul_comm]

noncomputable def localCutOccurrences {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    Finset (LocalVertexOccurrence ts) := D.toLeft.disjSum (circleCutPreimage ts D.toRight)

@[simp] theorem localCutOccurrences_square_mem {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (b : SquareOccurrence (Shapes ts)) :
    (.inl b : LocalVertexOccurrence ts) ∈ localCutOccurrences ts D ↔ (.inl b : Vertex ts) ∈ D := by
  simp [localCutOccurrences]

@[simp] theorem localCutOccurrences_circle_mem {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts))
    (a : CircleOccurrence (Shapes ts)) :
    (.inr a : LocalVertexOccurrence ts) ∈ localCutOccurrences ts D ↔
      (.inr (occurrenceNode ts a) : Vertex ts) ∈ D := by
  simp [localCutOccurrences,circleCutPreimage]

theorem localCutOccurrences_card_le {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (D : Finset (Vertex ts)) :
    (localCutOccurrences ts D).card ≤ D.toLeft.card + 2*D.toRight.card := by
  unfold localCutOccurrences
  rw [Finset.card_disjSum]
  exact Nat.add_le_add_left (circleCutPreimage_card_le_twice ts D.toRight) _

def actualBoundedLocalVertex {k Dv : ℕ} (ts : Fin k → Quantitative.DerivationTree)
    (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv) :
    LocalVertexOccurrence ts → BoundedRawLocalVertex k Dv
  | .inl b => (b.1,.inl (actualBoundedRawRow ts hsize b).2)
  | .inr a => (a.1,.inr ⟨a.2.val,lt_of_lt_of_le a.2.isLt
      ((Nat.le_add_left _ _).trans (hsize a.1))⟩)

noncomputable def actualRawLocalCutSupport {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    (D : Finset (Vertex ts)) : Finset (BoundedRawLocalVertex k Dv) :=
  (localCutOccurrences ts D).image (actualBoundedLocalVertex ts hsize)

theorem actualRawLocalCutSupport_card_le {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    (D : Finset (Vertex ts)) :
    (actualRawLocalCutSupport ts hsize D).card ≤ D.toLeft.card + 2*D.toRight.card :=
  Finset.card_image_le.trans (localCutOccurrences_card_le ts D)

noncomputable def prefixCutsFromRawSupport {k Dv : ℕ}
    (K : Finset (BoundedRawLocalVertex k Dv)) (j : Fin k) : Finset (ℕ ⊕ ℕ) :=
  (K.filter (fun z => z.1 = j)).image (fun z => Sum.map Fin.val Fin.val z.2)

/-- The complete literal prefix cut is recovered from universal metadata,
including its boundary copies, before any unknown block tree is read. -/
theorem prefixCutsFromRawSupport_actual {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    (D : Finset (Vertex ts)) (j : Fin k) :
    prefixCutsFromRawSupport (actualRawLocalCutSupport ts hsize D) j = prefixRawCuts ts D j := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,hzx⟩ := Finset.mem_image.mp hx
    obtain ⟨hzK,hzj⟩ := Finset.mem_filter.mp hz
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hzK
    subst z
    cases v with
    | inl a =>
      rcases a with ⟨i,b⟩
      change i = j at hzj
      subst j
      exact Finset.mem_image.mpr ⟨.inl b,
        (mem_prefixBlockCut ts D i (.inl b)).mpr
          ((localCutOccurrences_square_mem ts D ⟨i,b⟩).mp hv),hzx⟩
    | inr a =>
      rcases a with ⟨i,c⟩
      change i = j at hzj
      subst j
      exact Finset.mem_image.mpr ⟨.inr c,
        (mem_prefixBlockCut ts D i (.inr c)).mpr
          ((localCutOccurrences_circle_mem ts D ⟨i,c⟩).mp hv),hzx⟩
  · intro hx
    obtain ⟨v,hv,hvx⟩ := Finset.mem_image.mp hx
    cases v with
    | inl b =>
      let a : LocalVertexOccurrence ts := .inl ⟨j,b⟩
      have ha : a ∈ localCutOccurrences ts D := (localCutOccurrences_square_mem ts D ⟨j,b⟩).mpr
        ((mem_prefixBlockCut ts D j (.inl b)).mp hv)
      exact Finset.mem_image.mpr ⟨actualBoundedLocalVertex ts hsize a,
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,rfl⟩,hvx⟩
    | inr c =>
      let a : LocalVertexOccurrence ts := .inr ⟨j,c⟩
      have ha : a ∈ localCutOccurrences ts D := (localCutOccurrences_circle_mem ts D ⟨j,c⟩).mpr
        ((mem_prefixBlockCut ts D j (.inr c)).mp hv)
      exact Finset.mem_image.mpr ⟨actualBoundedLocalVertex ts hsize a,
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,rfl⟩,hvx⟩

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `raw_metadata` -/

section

/-!
# Actual universal raw metadata encoding

A single polynomial alphabet records actual exceptional square anchors and
slot mates, preferred cut-circle anchors, raw local cuts, and canonical
prefix seed images. No tree value occurs in the output type.
-/

open scoped BigOperators Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem actualBoundedRawSlot_injective {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv) :
    Function.Injective (actualBoundedRawSlot ts hsize) := by
  intro a b h
  apply rawSlot_injective ts
  simpa only [actualBoundedRawSlot_value] using congrArg boundedRawSlotValue h

noncomputable def rawExceptionalAnchorGraph {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    (p : TraceOverlapPattern (Shapes ts)) :
    Finset (BoundedRawRow k Dv × BoundedRawRow k Dv) :=
  sparseFunctionGraph (exceptionalSquareOccurrences p) (exceptionalSquareAnchor ts p)
    (actualBoundedRawRow ts hsize) (actualBoundedRawRow ts hsize)

noncomputable def rawExceptionalMateGraph {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) :
    Finset (BoundedRawSlot k Dv × BoundedRawSlot k Dv) :=
  sparseFunctionGraph (Finset.univ : Finset (ExceptionalSlot ts (exceptionalSquareOccurrences p)))
    (fun a => W.mate a.val.val) (fun a => actualBoundedRawSlot ts hsize a.val)
    (actualBoundedRawSlot ts hsize)

noncomputable def rawCircleAnchorGraph {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) :
    Finset (BoundedRawCircleNode k Dv × BoundedRawCircleNode k Dv) :=
  sparseFunctionGraph (expandedCircleCuts ts W) (fun x => preferredCircleAnchor ts W x.val)
    (actualBoundedRawCircle ts hsize) (actualBoundedRawCircle ts hsize)

noncomputable def rawPrefixSeedGraph {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) :
    Finset (BoundedRawSlot k Dv × BoundedRawSlot k Dv) :=
  sparseFunctionGraph (prefixSeedRows ts (mateVertexCuts ts W))
    (fun b => W.mate (rowFiberSlot ts b.val (prefixCanonicalEnter ts (mateVertexCuts ts W) b.val)))
    (fun b => actualBoundedRawSlot ts hsize
      (rowFiberSlot ts b (prefixCanonicalEnter ts (mateVertexCuts ts W) b)))
    (actualBoundedRawSlot ts hsize)

theorem rawExceptionalMateGraph_card_le {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) :
    (rawExceptionalMateGraph ts hsize W).card ≤ 4*(exceptionalSquareOccurrences p).card := by
  apply (sparseFunctionGraph_card_le _ _ _ _).trans_eq
  rw [Finset.card_univ]
  simpa only [Nat.card_eq_fintype_card] using exceptionalSlot_card ts (exceptionalSquareOccurrences p)

/-- Actual metadata lies in one alphabet independent of the input word.
The support hypotheses will be instantiated by direct terminal budgets. -/
noncomputable def universalRawMetadata {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) (e c r : ℕ)
    (he : (exceptionalSquareOccurrences p).card ≤ e)
    (hc : (expandedCircleCuts ts W).card ≤ c)
    (hr : (prefixSeedRows ts (mateVertexCuts ts W)).card ≤ r) :
    UniversalRawMetadataAlphabet k Dv e c r :=
  (⟨rawExceptionalAnchorGraph ts hsize p,(sparseFunctionGraph_card_le _ _ _ _).trans he⟩,
    ⟨rawExceptionalMateGraph ts hsize W,(rawExceptionalMateGraph_card_le ts hsize W).trans
      (Nat.mul_le_mul_left 4 he)⟩,
    ⟨rawCircleAnchorGraph ts hsize W,(sparseFunctionGraph_card_le _ _ _ _).trans hc⟩,
    ⟨actualRawLocalCutSupport ts hsize (mateVertexCuts ts W),by
      have h := actualRawLocalCutSupport_card_le ts hsize (mateVertexCuts ts W)
      rw [mateVertexCuts_toLeft,mateVertexCuts_toRight] at h
      omega⟩,
    ⟨rawPrefixSeedGraph ts hsize W,(sparseFunctionGraph_card_le _ _ _ _).trans hr⟩)

noncomputable def universalMetadataPrefixCuts {k Dv e c r : ℕ}
    (R : UniversalRawMetadataAlphabet k Dv e c r) (j : Fin k) : Finset (ℕ ⊕ ℕ) :=
  prefixCutsFromRawSupport R.2.2.2.1.val j

@[simp] theorem universalMetadataPrefixCuts_actual {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) (e c r : ℕ)
    (he : (exceptionalSquareOccurrences p).card ≤ e)
    (hc : (expandedCircleCuts ts W).card ≤ c)
    (hr : (prefixSeedRows ts (mateVertexCuts ts W)).card ≤ r) (j : Fin k) :
    universalMetadataPrefixCuts (universalRawMetadata ts hsize W e c r he hc hr) j =
      prefixRawCuts ts (mateVertexCuts ts W) j := prefixCutsFromRawSupport_actual ts hsize _ j

/-- Equal metadata derives the entire shared raw cut for DIFFERENT input
words. No physical vertex equivalence or common tree values are assumed. -/
theorem universalRawMetadata_prefixCuts_eq {k Dv : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv) (hsize' : ∀ i, (Shapes us i).vertexCount ≤ Dv)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (e c r : ℕ)
    (he : (exceptionalSquareOccurrences p).card ≤ e) (he' : (exceptionalSquareOccurrences q).card ≤ e)
    (hc : (expandedCircleCuts ts W).card ≤ c) (hc' : (expandedCircleCuts us V).card ≤ c)
    (hr : (prefixSeedRows ts (mateVertexCuts ts W)).card ≤ r)
    (hr' : (prefixSeedRows us (mateVertexCuts us V)).card ≤ r)
    (hR : universalRawMetadata ts hsize W e c r he hc hr =
      universalRawMetadata us hsize' V e c r he' hc' hr') :
    ∀ j, prefixRawCuts ts (mateVertexCuts ts W) j = prefixRawCuts us (mateVertexCuts us V) j := by
  intro j
  have h := congrArg (fun R : UniversalRawMetadataAlphabet k Dv e c r => universalMetadataPrefixCuts R j) hR
  simpa only [universalMetadataPrefixCuts_actual] using h

noncomputable def universalInitialCutBlocks {k Dv e c r : ℕ}
    (R : UniversalRawMetadataAlphabet k Dv e c r) : Finset (Fin k) := R.2.2.2.1.val.image Prod.fst

noncomputable def universalInitialExceptionalBlocks {k Dv e c r : ℕ}
    (R : UniversalRawMetadataAlphabet k Dv e c r) : Finset (Fin k) :=
  R.1.val.image (fun a => a.1.1)

/-- The initial exceptional block addresses are read from the metadata,
without an independent list of tree-placement labels. -/
theorem universalInitialExceptionalBlocks_actual {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    {p : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) (e c r : ℕ)
    (he : (exceptionalSquareOccurrences p).card ≤ e)
    (hc : (expandedCircleCuts ts W).card ≤ c)
    (hr : (prefixSeedRows ts (mateVertexCuts ts W)).card ≤ r) :
    universalInitialExceptionalBlocks (universalRawMetadata ts hsize W e c r he hc hr) =
      (exceptionalSquareOccurrences p).image (fun b => b.1) := by
  have hd := sparseFunctionGraph_domain (exceptionalSquareOccurrences p) (exceptionalSquareAnchor ts p)
    (actualBoundedRawRow ts hsize) (actualBoundedRawRow ts hsize)
  have h := congrArg (fun E : Finset (BoundedRawRow k Dv) => E.image Prod.fst) hd
  simpa only [universalInitialExceptionalBlocks,universalRawMetadata,rawExceptionalAnchorGraph,
    Finset.image_image,Function.comp_def,actualBoundedRawRow] using h

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `raw_metadata_faithful` -/

section

/-!
# Proved faithfulness and raw seed lookup of universal metadata

After tree words are reconstructed, equal raw metadata recovers the exact
compact exceptional/circle records used by the existing pattern decoder.
Before tree words agree, common raw seed source addresses already derive
common raw seed target addresses, by functionality of the sparse graph.
-/

open scoped Classical

namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

private theorem exceptionalMateRecord_ext_lookup {k : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (R Q : ExceptionalMateRecord ts)
    (hS : R.1 = Q.1) (hlook : ∀ a, exceptionalRecordMate ts R a = exceptionalRecordMate ts Q a) : R = Q := by
  rcases R with ⟨S,f⟩
  rcases Q with ⟨T,g⟩
  change S = T at hS
  subst T
  apply congrArg (fun f : ExceptionalMateMatching ts S => (⟨S,f⟩ : ExceptionalMateRecord ts))
  apply Wick.Pairing.ext
  intro a
  apply Subtype.ext
  have h := hlook a.val
  change (if _ : slotSquare ts a.val ∈ S then some ((f.val ⟨a.val,a.property⟩).val) else none) =
    (if _ : slotSquare ts a.val ∈ S then some ((g.val ⟨a.val,a.property⟩).val) else none) at h
  rw [dite_eq_left a.property,dite_eq_left a.property] at h
  exact Option.some.inj h

private theorem exceptional_mates_eq_of_raw_graph {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    {p q : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (hE : exceptionalSquareOccurrences p = exceptionalSquareOccurrences q)
    (hG : rawExceptionalMateGraph ts hsize W = rawExceptionalMateGraph ts hsize V)
    (a : FourierSlotOccurrence (Shapes ts)) (ha : slotSquare ts a ∈ exceptionalSquareOccurrences p) :
    W.mate a = V.mate a := by
  have haq : slotSquare ts a ∈ exceptionalSquareOccurrences q := hE ▸ ha
  let aP : ExceptionalSlot ts (exceptionalSquareOccurrences p) := ⟨a,ha⟩
  let aQ : ExceptionalSlot ts (exceptionalSquareOccurrences q) := ⟨a,haq⟩
  have hi : Function.Injective
      (fun b : ExceptionalSlot ts (exceptionalSquareOccurrences q) => actualBoundedRawSlot ts hsize b.val) := by
    intro b c h
    exact Subtype.ext (actualBoundedRawSlot_injective ts hsize h)
  have h := sparseFunctionGraph_target_eq
    (Finset.univ : Finset (ExceptionalSlot ts (exceptionalSquareOccurrences p)))
    (Finset.univ : Finset (ExceptionalSlot ts (exceptionalSquareOccurrences q)))
    (fun b => W.mate b.val.val) (fun b => V.mate b.val.val)
    (fun b => actualBoundedRawSlot ts hsize b.val) (actualBoundedRawSlot ts hsize)
    (fun b => actualBoundedRawSlot ts hsize b.val) (actualBoundedRawSlot ts hsize)
    hi hG ⟨aP,Finset.mem_univ _⟩ ⟨aQ,Finset.mem_univ _⟩ rfl
  exact actualBoundedRawSlot_injective ts hsize h

/-- One common raw alphabet recovers all THREE exact compact records.
No regular-row mates or circle class relations are part of its hypotheses. -/
theorem universalRawMetadata_compact_records_eq {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    {p q : TraceOverlapPattern (Shapes ts)} (W : OverlapWickWitness p) (V : OverlapWickWitness q)
    (e c r : ℕ)
    (he : (exceptionalSquareOccurrences p).card ≤ e) (he' : (exceptionalSquareOccurrences q).card ≤ e)
    (hc : (expandedCircleCuts ts W).card ≤ c) (hc' : (expandedCircleCuts ts V).card ≤ c)
    (hr : (prefixSeedRows ts (mateVertexCuts ts W)).card ≤ r)
    (hr' : (prefixSeedRows ts (mateVertexCuts ts V)).card ≤ r)
    (hR : universalRawMetadata ts hsize W e c r he hc hr =
      universalRawMetadata ts hsize V e c r he' hc' hr') :
    exceptionalSquareAnchorRecord ts p = exceptionalSquareAnchorRecord ts q ∧
      exceptionalMateRecord ts W = exceptionalMateRecord ts V ∧
      circleAnchorRecord ts W = circleAnchorRecord ts V := by
  have hSq : rawExceptionalAnchorGraph ts hsize p = rawExceptionalAnchorGraph ts hsize q :=
    congrArg (fun R : UniversalRawMetadataAlphabet k Dv e c r => R.1.val) hR
  have hSlot : rawExceptionalMateGraph ts hsize W = rawExceptionalMateGraph ts hsize V :=
    congrArg (fun R : UniversalRawMetadataAlphabet k Dv e c r => R.2.1.val) hR
  have hCir : rawCircleAnchorGraph ts hsize W = rawCircleAnchorGraph ts hsize V :=
    congrArg (fun R : UniversalRawMetadataAlphabet k Dv e c r => R.2.2.1.val) hR
  have hA : exceptionalSquareAnchorRecord ts p = exceptionalSquareAnchorRecord ts q :=
    sparseFunctionGraph_record_injective (actualBoundedRawRow ts hsize) (actualBoundedRawRow ts hsize)
      (actualBoundedRawRow_injective ts hsize) (actualBoundedRawRow_injective ts hsize) hSq
  have hC : circleAnchorRecord ts W = circleAnchorRecord ts V :=
    sparseFunctionGraph_record_injective (actualBoundedRawCircle ts hsize) (actualBoundedRawCircle ts hsize)
      (actualBoundedRawCircle_injective ts hsize) (actualBoundedRawCircle_injective ts hsize) hCir
  have hE : exceptionalSquareOccurrences p = exceptionalSquareOccurrences q := congrArg Sigma.fst hA
  have hM : exceptionalMateRecord ts W = exceptionalMateRecord ts V := by
    apply exceptionalMateRecord_ext_lookup ts _ _ hE
    intro a
    by_cases ha : slotSquare ts a ∈ exceptionalSquareOccurrences p
    · have haq := hE ▸ ha
      rw [exceptionalRecordMate_actual ts W a ha,exceptionalRecordMate_actual ts V a haq]
      exact congrArg some (exceptional_mates_eq_of_raw_graph ts hsize W V hE hSlot a ha)
    · have haq : slotSquare ts a ∉ exceptionalSquareOccurrences q := by simpa only [← hE] using ha
      change (if _ : slotSquare ts a ∈ exceptionalSquareOccurrences p then some (W.mate a) else none) =
        (if _ : slotSquare ts a ∈ exceptionalSquareOccurrences q then some (V.mate a) else none)
      rw [dite_eq_right ha,dite_eq_right haq]
  exact ⟨hA,hM,hC⟩

private theorem prefixSeedSourceCode_injective {k Dv : ℕ}
    (ts : Fin k → Quantitative.DerivationTree) (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv)
    (D : Finset (Vertex ts)) : Function.Injective (fun b : SquareOccurrence (Shapes ts) =>
      actualBoundedRawSlot ts hsize (rowFiberSlot ts b (prefixCanonicalEnter ts D b))) := by
  intro a b h
  have hh := congrArg (slotSquare ts) (actualBoundedRawSlot_injective ts hsize h)
  simpa only [slotSquare_rowFiberSlot] using hh

/-- Raw seed target lookup is valid across DIFFERENT tree words. Source
addresses come from the proved prefix-local frontier; no target equality
or common physical component labeling is supplied. -/
theorem universalRawMetadata_seed_target_eq {k Dv : ℕ}
    (ts us : Fin k → Quantitative.DerivationTree)
    (hsize : ∀ i, (Shapes ts i).vertexCount ≤ Dv) (hsize' : ∀ i, (Shapes us i).vertexCount ≤ Dv)
    {p : TraceOverlapPattern (Shapes ts)} {q : TraceOverlapPattern (Shapes us)}
    (W : OverlapWickWitness p) (V : OverlapWickWitness q) (e c r : ℕ)
    (he : (exceptionalSquareOccurrences p).card ≤ e) (he' : (exceptionalSquareOccurrences q).card ≤ e)
    (hc : (expandedCircleCuts ts W).card ≤ c) (hc' : (expandedCircleCuts us V).card ≤ c)
    (hr : (prefixSeedRows ts (mateVertexCuts ts W)).card ≤ r)
    (hr' : (prefixSeedRows us (mateVertexCuts us V)).card ≤ r)
    (hR : universalRawMetadata ts hsize W e c r he hc hr =
      universalRawMetadata us hsize' V e c r he' hc' hr')
    (a : prefixSeedRows ts (mateVertexCuts ts W)) (b : prefixSeedRows us (mateVertexCuts us V))
    (hsource : rawSlot (rowFiberSlot ts a.val (prefixCanonicalEnter ts (mateVertexCuts ts W) a.val)) =
      rawSlot (rowFiberSlot us b.val (prefixCanonicalEnter us (mateVertexCuts us V) b.val))) :
    rawSlot (W.mate (rowFiberSlot ts a.val (prefixCanonicalEnter ts (mateVertexCuts ts W) a.val))) =
      rawSlot (V.mate (rowFiberSlot us b.val (prefixCanonicalEnter us (mateVertexCuts us V) b.val))) := by
  have hG : rawPrefixSeedGraph ts hsize W = rawPrefixSeedGraph us hsize' V :=
    congrArg (fun R : UniversalRawMetadataAlphabet k Dv e c r => R.2.2.2.2.val) hR
  have hsrc : actualBoundedRawSlot ts hsize
      (rowFiberSlot ts a.val (prefixCanonicalEnter ts (mateVertexCuts ts W) a.val)) =
      actualBoundedRawSlot us hsize'
        (rowFiberSlot us b.val (prefixCanonicalEnter us (mateVertexCuts us V) b.val)) := by
    apply boundedRawSlotValue_injective k Dv
    simpa only [actualBoundedRawSlot_value] using hsource
  have h := sparseFunctionGraph_target_eq
    (prefixSeedRows ts (mateVertexCuts ts W)) (prefixSeedRows us (mateVertexCuts us V))
    (fun a => W.mate (rowFiberSlot ts a.val (prefixCanonicalEnter ts (mateVertexCuts ts W) a.val)))
    (fun b => V.mate (rowFiberSlot us b.val (prefixCanonicalEnter us (mateVertexCuts us V) b.val)))
    (fun a => actualBoundedRawSlot ts hsize
      (rowFiberSlot ts a (prefixCanonicalEnter ts (mateVertexCuts ts W) a)))
    (actualBoundedRawSlot ts hsize)
    (fun b => actualBoundedRawSlot us hsize'
      (rowFiberSlot us b (prefixCanonicalEnter us (mateVertexCuts us V) b)))
    (actualBoundedRawSlot us hsize') (prefixSeedSourceCode_injective us hsize' _) hG a b hsrc
  simpa only [actualBoundedRawSlot_value] using congrArg boundedRawSlotValue h

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end

/-! ## `metadata_polynomial_bound` -/

section

/-! # A single polynomial base for all actual raw metadata -/

set_option maxRecDepth 4096

open scoped Classical
namespace EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

theorem universalRawMetadataAlphabet_card_le_one_pool (k Dv e c r : ℕ) :
    Nat.card (UniversalRawMetadataAlphabet k Dv e c r) ≤
      (5*((k+1)*(Dv+1))^4)^(6*e+3*c+r) := by
  let P := (k+1)*(Dv+1)
  have hP : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by dsimp [P]; positivity)
  have hkd : k*Dv ≤ P := by dsimp [P]; nlinarith
  have hD : Dv ≤ P := by dsimp [P]; nlinarith
  have hcir : k*Dv+k ≤ P := by dsimp [P]; nlinarith
  have hP2 : 1 ≤ P^2 := one_le_pow₀ hP
  have hP4 : 1 ≤ P^4 := one_le_pow₀ hP
  have hPP : P^2 ≤ P^4 := Nat.pow_le_pow_right hP (by omega)
  have hkd2 : k*Dv^2 ≤ P^2 := by
    have hh := Nat.mul_le_mul hkd hD
    nlinarith only [hh]
  have hrow : (k*Dv)^2+1 ≤ 5*P^4 := by
    have hh := Nat.pow_le_pow_left hkd 2
    omega
  have hslot : (2*k*Dv^2)^2+1 ≤ 5*P^4 := by
    have hh : 2*k*Dv^2 ≤ 2*P^2 := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hkd2
    have hp := Nat.pow_le_pow_left hh 2
    have he : (2*P^2)^2 = 4*P^4 := by ring
    rw [he] at hp
    omega
  have hcircle : (k*Dv+k)^2+1 ≤ 5*P^4 := by
    have hh := Nat.pow_le_pow_left hcir 2
    omega
  have hlocal : 2*k*Dv+1 ≤ 5*P^4 := by
    have hP1 : P ≤ P^2 := by nlinarith
    calc
      _ = 2*(k*Dv)+1 := by ring
      _ ≤ 2*P+1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hkd) 1
      _ ≤ _ := by omega
  calc
    _ ≤ ((k*Dv)^2+1)^e * ((2*k*Dv^2)^2+1)^(4*e) *
        ((k*Dv+k)^2+1)^c * (2*k*Dv+1)^(e+2*c) * ((2*k*Dv^2)^2+1)^r :=
      universalRawMetadataAlphabet_card_le k Dv e c r
    _ ≤ (5*P^4)^e*(5*P^4)^(4*e)*(5*P^4)^c*(5*P^4)^(e+2*c)*(5*P^4)^r := by
      gcongr
    _ = _ := by
      simp only [← pow_add]
      congr 1
      omega

theorem terminalUniversalMetadata_card_le (k Dv δ : ℕ) :
    Nat.card (UniversalRawMetadataAlphabet k Dv (6*δ) (36*δ) (97*δ) ×
        (Fin (96*δ) → Fin 3)) ≤
      ((5^241*3^96)*((k+1)*(Dv+1))^964)^δ := by
  rw [Nat.card_prod]
  have hc := universalRawMetadataAlphabet_card_le_one_pool k Dv (6*δ) (36*δ) (97*δ)
  have he : 6*(6*δ)+3*(36*δ)+97*δ = 241*δ := by omega
  rw [he] at hc
  have ht : Nat.card (Fin (96*δ) → Fin 3) = 3^(96*δ) := by
    rw [Nat.card_fun,Nat.card_fin,Nat.card_fin]
  rw [ht]
  calc
    _ ≤ (5*((k+1)*(Dv+1))^4)^(241*δ) * 3^(96*δ) := Nat.mul_le_mul_right _ hc
    _ = _ := by
      rw [pow_mul,pow_mul,← mul_pow]
      have hbase : (5*((k+1)*(Dv+1))^4)^241*3^96 =
          (5^241*3^96)*((k+1)*(Dv+1))^964 := by
        rw [mul_pow,← pow_mul,show 4*241 = 964 by decide]
        exact mul_right_comm _ _ _
      exact congrArg (fun n : ℕ => n^δ) hbase

end EllipsoidFitting.Graph.OriginalEstimatesProof.CorePhysical

end
