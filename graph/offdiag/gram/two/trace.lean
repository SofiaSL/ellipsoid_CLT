import graph.offdiag.gram.glued.sample
import graph.wick.copy_partition
import graph.offdiag.gram.opened

/-!
# Trace

This module collects the following parts, each in its own section:

- `trace_leading_anchor_invariance`: INERT74, UNCOMPILED. Concrete covariance-survivor and protected-cut transport through deletion of ONE genuinely mate-closed original interval in copy0. All original H1 Gaussian slots/colors, actual pr
- `trace_shared_root_numeric_gluing`: INERT74, UNCOMPILED. Actual proper numerical gluing at ONE shared sample root. All original H1 slots, numerical labels and proper pairs stay literal. The external matching is the computed oldRaw, not 
-/

/-! ## `trace_leading_anchor_invariance` -/

section

/-! INERT74, UNCOMPILED. Concrete covariance-survivor and protected-cut
transport through deletion of ONE genuinely mate-closed original interval
in copy0. All original H1 Gaussian slots/colors, actual proper numerical
labels and both cyclic copies are retained. The external matching is
COMPUTED by restriction through the existing original cyclic slot map;
no supplied decoder/conjugacy/invariance callback is assumed.

An actual native leading interval supplies the literal mate-closure and
sample-closing hypotheses below. Zero local/exterior lengths are included
as carriers; an existing cross-copy anchor itself forces a nonempty
exterior. No H2 endpoint singleton exclusion is used. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite OriginalEstimatesProof

abbrev Slots (k ell : ℕ) := GramWickSlot k ⊕ GramWickSlot ell
abbrev Factors (k ell : ℕ) := GramTraceFactor k ⊕ GramTraceFactor ell

def color {k ell : ℕ} : Slots k ell→ Factors k ell := Sum.map Sigma.fst Sigma.fst
def copy {k ell : ℕ} : Slots k ell→ Fin 2 := Sum.elim (fun _=>0) (fun _=>1)
abbrev Raw (k ell : ℕ) := Wick.Pairing (color (k:=k) (ell:=ell))

def intervalHit {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) :
    Slots k ell→ Prop
  | .inl z=>z.1.1∈gramLocalCyclicEdges hk a hn
  | .inr _=>False

def IntervalClosed {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) : Prop := ∀z,intervalHit hk a hn z→ intervalHit hk a hn (P.val z)

def oldFactor {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (_hn : n ≤ k) :
    Factors (k-n) ell→ Factors k ell
  | .inl f=>.inl (gramLocalCyclicFactor hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) f)
  | .inr f=>.inr f

def oldSlot {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (_hn : n ≤ k) :
    Slots (k-n) ell→ Slots k ell
  | .inl z=>.inl (gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) z)
  | .inr z=>.inr z

@[simp] theorem oldSlot_color {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (z : Slots (k-n) ell) : color (oldSlot hk a hn z)=oldFactor hk a hn (color z) := by
  cases z <;> rfl

@[simp] theorem oldSlot_copy {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (z : Slots (k-n) ell) : copy (oldSlot hk a hn z)=copy z := by cases z <;> rfl

theorem oldSlot_injective {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k) :
    Function.Injective (oldSlot (ell:=ell) hk a hn) := by
  intro z w h
  cases z with
  | inl z=>cases w with
    | inl w=>
      apply congrArg Sum.inl
      exact gramLocalCyclicSlot_injective hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) (Sum.inl.inj h)
    | inr w=>exact False.elim (Sum.inl_ne_inr h)
  | inr z=>cases w with
    | inl w=>exact False.elim (Sum.inr_ne_inl h)
    | inr w=>exact congrArg Sum.inr (Sum.inr.inj h)

/-- The image is the ACTUAL complementary original slots, not an arbitrary
selected subfamily. Both copies and the Fin1 ordinal are kept. -/
theorem oldSlot_range_iff {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (z : Slots k ell) : (∃w,oldSlot hk a hn w=z)↔¬intervalHit hk a hn z := by
  cases z with
  | inr z=>
    constructor
    · intro _ h;exact h
    · intro _;exact ⟨.inr z,rfl⟩
  | inl z=>
    constructor
    · rintro ⟨w,hw⟩
      cases w with
      | inr w=>exact False.elim (Sum.inr_ne_inl hw)
      | inl w=>
        have he : gramLocalCyclicSlot hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) w=z :=
          Sum.inl.inj hw
        have hm:=(gramLocalCyclicSlot_range_iff hk (gramChronologicalEdgeAt hk a n)
          (Nat.sub_le k n) z).mp ⟨w,he⟩
        rw [gramLocalCyclicComplementEdges hk a hn] at hm
        exact (Finset.mem_sdiff.mp hm).2
    · intro hz
      have hm : z.1.1∈gramLocalCyclicEdges hk (gramChronologicalEdgeAt hk a n)
          (Nat.sub_le k n) := by
        rw [gramLocalCyclicComplementEdges hk a hn]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hz⟩
      obtain ⟨w,hw⟩ := (gramLocalCyclicSlot_range_iff hk (gramChronologicalEdgeAt hk a n)
        (Nat.sub_le k n) z).mpr hm
      exact ⟨.inl w,congrArg Sum.inl hw⟩

theorem outside_mate {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (z : Slots k ell)
    (hz : ¬intervalHit hk a hn z) : ¬intervalHit hk a hn (P.val z) := by
  intro hm
  have hh:=hP (P.val z) hm
  rw [P.property.1] at hh
  exact hz hh

noncomputable def oldMate {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (z : Slots (k-n) ell) : Slots (k-n) ell :=
  Classical.choose ((oldSlot_range_iff hk a hn (P.val (oldSlot hk a hn z))).mpr
    (outside_mate hk a hn P hP _ ((oldSlot_range_iff hk a hn _).mp ⟨z,rfl⟩)))

@[simp] theorem oldMate_original {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (z : Slots (k-n) ell) :
    oldSlot hk a hn (oldMate hk a hn P hP z)=P.val (oldSlot hk a hn z) :=
  Classical.choose_spec ((oldSlot_range_iff hk a hn (P.val (oldSlot hk a hn z))).mpr
    (outside_mate hk a hn P hP _ ((oldSlot_range_iff hk a hn _).mp ⟨z,rfl⟩)))

/-- The actual external original-color matching is derived from P. -/
noncomputable def oldRaw {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) : Raw (k-n) ell := by
  let f:=oldMate hk a hn P hP
  have hf : Function.Involutive f := by
    intro z
    apply oldSlot_injective hk a hn
    rw [oldMate_original,oldMate_original,P.property.1]
  refine ⟨⟨f,f,hf,hf⟩,hf,?_⟩
  intro z hz
  have he : oldFactor hk a hn (color (f z))=oldFactor hk a hn (color z) :=
    congrArg (oldFactor hk a hn) hz
  rw [←oldSlot_color,←oldSlot_color] at he
  dsimp only [f] at he
  rw [oldMate_original] at he
  exact P.property.2 _ he

@[simp] theorem oldRaw_original {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (z : Slots (k-n) ell) :
    oldSlot hk a hn ((oldRaw hk a hn P hP).val z)=P.val (oldSlot hk a hn z) :=
  oldMate_original hk a hn P hP z

def Crossing {k ell : ℕ} (P : Raw k ell) (z : Slots k ell) : Prop := copy (P.val z)≠copy z

theorem intervalHit_copy {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (z : Slots k ell) (hz : intervalHit hk a hn z) : copy z=0 := by
  cases z with
  | inl z=>rfl
  | inr z=>exact False.elim hz

/-- A REAL crossing slot and its mate cannot be consumed by the closed
single-copy interval; no H2 endpoint exclusion is invoked. -/
theorem crossing_outside {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (z : Slots k ell) (hz : Crossing P z) :
    ¬intervalHit hk a hn z ∧¬intervalHit hk a hn (P.val z) := by
  have hnot : ¬intervalHit hk a hn z := by
    intro hi
    apply hz
    exact (intervalHit_copy hk a hn _ (hP z hi)).trans (intervalHit_copy hk a hn z hi).symm
  exact ⟨hnot,outside_mate hk a hn P hP z hnot⟩

theorem oldRaw_crossing_iff {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (z : Slots (k-n) ell) :
    Crossing (oldRaw hk a hn P hP) z↔Crossing P (oldSlot hk a hn z) := by
  change copy ((oldRaw hk a hn P hP).val z)≠copy z↔_
  rw [←oldSlot_copy hk a hn ((oldRaw hk a hn P hP).val z),
    ←oldSlot_copy hk a hn z,oldRaw_original]
  rfl

/-- Every actual whole-trace crossing is retained, and every original
crossing anchor has ONE actual old-slot address. -/
noncomputable def crossingAnchorEquiv {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) :
    {z : Slots (k-n) ell //Crossing (oldRaw hk a hn P hP) z}≃
      {z : Slots k ell //Crossing P z} where
  toFun z:=⟨oldSlot hk a hn z.val,(oldRaw_crossing_iff hk a hn P hP z.val).mp z.property⟩
  invFun z:=by
    let w:=Classical.choose ((oldSlot_range_iff hk a hn z.val).mpr
      (crossing_outside hk a hn P hP z.val z.property).1)
    have hw : oldSlot hk a hn w=z.val:=Classical.choose_spec
      ((oldSlot_range_iff hk a hn z.val).mpr (crossing_outside hk a hn P hP z.val z.property).1)
    exact ⟨w,(oldRaw_crossing_iff hk a hn P hP w).mpr (hw.symm ▸ z.property)⟩
  left_inv z:=by
    apply Subtype.ext
    apply oldSlot_injective hk a hn
    exact Classical.choose_spec ((oldSlot_range_iff hk a hn (oldSlot hk a hn z.val)).mpr
      (crossing_outside hk a hn P hP _ ((oldRaw_crossing_iff hk a hn P hP z.val).mp z.property)).1)
  right_inv z:=by
    apply Subtype.ext
    exact Classical.choose_spec ((oldSlot_range_iff hk a hn z.val).mpr
      (crossing_outside hk a hn P hP z.val z.property).1)

/-- Whole-copy isolation is derived in BOTH directions. The closed local
slots are all in copy0; the external original mate is unchanged. -/
theorem oldRaw_copyIsolated_iff {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (c : Fin 2) :
    Wick.CopyIsolated copy (oldRaw hk a hn P hP) c↔Wick.CopyIsolated copy P c := by
  constructor
  · intro h z hz
    by_cases hi : intervalHit hk a hn z
    · exact (intervalHit_copy hk a hn _ (hP z hi)).trans
        ((intervalHit_copy hk a hn z hi).symm.trans hz)
    · obtain ⟨w,rfl⟩ := (oldSlot_range_iff hk a hn z).mpr hi
      rw [←oldRaw_original,oldSlot_copy]
      exact h w ((oldSlot_copy hk a hn w).symm.trans hz)
  · intro h z hz
    have he:=h (oldSlot hk a hn z) ((oldSlot_copy hk a hn z).trans hz)
    rw [←oldRaw_original,oldSlot_copy] at he
    exact he

theorem oldRaw_isolatedCopies_eq {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) :
    Wick.isolatedCopies copy (oldRaw hk a hn P hP)=Wick.isolatedCopies copy P := by
  ext c
  simp only [Wick.isolatedCopies,Finset.mem_filter,Finset.mem_univ,true_and,
    oldRaw_copyIsolated_iff]

/-- Canonicality must use the PULLED-BACK ORIGINAL order. A cyclic interval
may rotate the exterior, so native lower lexicographic order is not silently
substituted. The full selected-cut dependence remains exact. -/
def CanonicalCrossing {k ell : ℕ} (rank : Slots k ell→ℕ) (P : Raw k ell) (z : Slots k ell) : Prop :=
  Crossing P z ∧∀ w,Crossing P w → rank z ≤ rank w

theorem oldRaw_canonicalCrossing_iff {k n ell : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (rank : Slots k ell→ℕ)
    (z : Slots (k-n) ell) :
    CanonicalCrossing (rank∘oldSlot hk a hn) (oldRaw hk a hn P hP) z↔
      CanonicalCrossing rank P (oldSlot hk a hn z) := by
  constructor
  · rintro ⟨hz,hmin⟩
    refine ⟨(oldRaw_crossing_iff hk a hn P hP z).mp hz,?_⟩
    intro w hw
    obtain ⟨v,hv⟩ := (oldSlot_range_iff hk a hn w).mpr (crossing_outside hk a hn P hP w hw).1
    have hvc : Crossing (oldRaw hk a hn P hP) v:=
      (oldRaw_crossing_iff hk a hn P hP v).mpr (hv.symm ▸ hw)
    simpa only [Function.comp_apply,hv] using hmin v hvc
  · rintro ⟨hz,hmin⟩
    refine ⟨(oldRaw_crossing_iff hk a hn P hP z).mpr hz,?_⟩
    intro w hw
    exact hmin (oldSlot hk a hn w) ((oldRaw_crossing_iff hk a hn P hP w).mp hw)

/-- SAME arbitrary original numerical coordinates are retained through
the actual old-slot mate equation; this states no independent label fiber. -/
theorem oldRaw_preserves_pulledCoordinate {k n ell : ℕ} {C : Type*}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (P : Raw k ell) (hP : IntervalClosed hk a hn P)
    (coord : Slots k ell→ C) (hc : Wick.PreservesPartition coord P) :
    Wick.PreservesPartition (coord∘oldSlot hk a hn) (oldRaw hk a hn P hP) := by
  intro z
  change coord (oldSlot hk a hn ((oldRaw hk a hn P hP).val z))=coord (oldSlot hk a hn z)
  rw [oldRaw_original]
  exact hc (oldSlot hk a hn z)



def numericCoordinate {k ell d m : ℕ} (X : GramWickLabeling k d m) (Y : GramWickLabeling ell d m) :
    Slots k ell→ Fin m×Fin d := Sum.elim (fun z=>X.numericCoordinate z.1) (fun z=>Y.numericCoordinate z.1)

/-- Actual numerical proper labels on the complementary cyclic copy.
All labels are literal restrictions of X, not independent new choices. -/
def oldNumericLabels {k n d m : ℕ} (hk : 0 < k) (a : Fin k) (_hn : n ≤ k)
    (X : GramWickLabeling k d m) : GramWickLabeling (k-n) d m where
  sample e:=X.sample (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) e)
  coordinate c:=X.coordinate
    (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) c.1,c.2)
  coordinate_distinct e:=X.coordinate_distinct
    (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) e)

/-- The only seam hypothesis is the TRUE original numeric closing relation
of the erased native interval. It changes neither trace's numerical labels. -/
theorem oldSlot_numericCoordinate {k n ell d m : ℕ} (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (X : GramWickLabeling k d m) (Y : GramWickLabeling ell d m)
    (hclose : X.sample (gramChronologicalEdgeAt hk a n)=X.sample a)
    (z : Slots (k-n) ell) :
    numericCoordinate (oldNumericLabels hk a hn X) Y z=
      numericCoordinate X Y (oldSlot hk a hn z) := by
  cases z with
  | inr z=>rfl
  | inl z=>
    have he:=gramLocalInterval_closing_complement X.pattern hk a hn hclose
    have hs:=gramLocalCyclicFactor_sample_setoid X.pattern.sample hk
      (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) he z.1
    change X.sample (gramFactorSample (gramLocalCyclicFactor hk (gramChronologicalEdgeAt hk a n)
      (Nat.sub_le k n) z.1))=
        X.sample (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n)
          (Nat.sub_le k n) (gramFactorSample z.1)) at hs
    apply Prod.ext
    · exact hs.symm
    · rfl

/-- This is the genuine standard numerical-pairing predicate on the old
TWO cyclic copies, with their actual proper D pairs. No source injection,
independence or framed metadata assumption has been introduced. -/
theorem oldRaw_preserves_numericLabels {k n ell d m : ℕ}
    (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (P : Raw k ell) (hP : IntervalClosed hk a hn P)
    (X : GramWickLabeling k d m) (Y : GramWickLabeling ell d m)
    (hclose : X.sample (gramChronologicalEdgeAt hk a n)=X.sample a)
    (hc : Wick.PreservesPartition (numericCoordinate X Y) P) :
    Wick.PreservesPartition (numericCoordinate (oldNumericLabels hk a hn X) Y)
      (oldRaw hk a hn P hP) := by
  intro z
  have he:=oldRaw_preserves_pulledCoordinate hk a hn P hP (numericCoordinate X Y) hc z
  change numericCoordinate X Y (oldSlot hk a hn ((oldRaw hk a hn P hP).val z))=
    numericCoordinate X Y (oldSlot hk a hn z) at he
  rw [←oldSlot_numericCoordinate hk a hn X Y hclose,
    ←oldSlot_numericCoordinate hk a hn X Y hclose] at he
  exact he

end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end

/-! ## `trace_shared_root_numeric_gluing` -/

section

/-! INERT74, UNCOMPILED. Actual proper numerical gluing at ONE shared
sample root. All original H1 slots, numerical labels and proper pairs stay
literal. The external matching is the computed oldRaw, not supplied data.
The exact local scalar remains an explicit rooted numeric fiber here;
its later identification with rooted leading T mass is separate. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading
open InitialWrapHermite OriginalEstimatesProof
variable {k n ell d m : ℕ}

abbrev PairLabels (k ell d m : ℕ) := GramWickLabeling k d m × GramWickLabeling ell d m
abbrev NumericLabels (P : Raw k ell) (d m : ℕ) :=
  {L : PairLabels k ell d m //Wick.PreservesPartition (numericCoordinate L.1 L.2) P}

def localSlot (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (z : GramWickSlot n) : Slots k ell :=
  .inl (gramLocalCyclicSlot hk a hn z)

theorem localSlot_injective (hk : 0 < k) (a : Fin k) (hn : n ≤ k) :
    Function.Injective (localSlot (ell:=ell) hk a hn) :=
  fun _ _ h=>gramLocalCyclicSlot_injective hk a hn (Sum.inl.inj h)

theorem localSlot_range_iff (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (z : Slots k ell) :
    (∃w,localSlot hk a hn w=z)↔intervalHit hk a hn z := by
  cases z with
  | inl z=>
    constructor
    · rintro ⟨w,h⟩
      exact (gramLocalCyclicSlot_range_iff hk a hn z).mp ⟨w,Sum.inl.inj h⟩
    · intro h
      obtain ⟨w,hw⟩ := (gramLocalCyclicSlot_range_iff hk a hn z).mpr h
      exact ⟨w,congrArg Sum.inl hw⟩
  | inr z=>
    constructor
    · rintro ⟨w,hw⟩
      exact False.elim (Sum.inl_ne_inr hw)
    · intro h
      exact False.elim h

noncomputable def localMate (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (z : GramWickSlot n) : GramWickSlot n :=
  Classical.choose ((localSlot_range_iff hk a hn (P.val (localSlot hk a hn z))).mpr
    (hP _ ((localSlot_range_iff hk a hn _).mp ⟨z,rfl⟩)))

@[simp] theorem localMate_original (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (z : GramWickSlot n) :
    localSlot hk a hn (localMate hk a hn P hP z)=P.val (localSlot hk a hn z) :=
  Classical.choose_spec ((localSlot_range_iff hk a hn (P.val (localSlot hk a hn z))).mpr
    (hP _ ((localSlot_range_iff hk a hn _).mp ⟨z,rfl⟩)))

noncomputable def localRaw (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) : GramRawPairing n := by
  let f:=localMate hk a hn P hP
  have hf : Function.Involutive f := by
    intro z
    apply localSlot_injective hk a hn
    rw [localMate_original,localMate_original,P.property.1]
  refine ⟨⟨f,f,hf,hf⟩,hf,?_⟩
  intro z hz
  have he:=congrArg (fun c : GramTraceFactor n=>(.inl (gramLocalCyclicFactor hk a hn c) : Factors k ell)) hz
  change color (localSlot hk a hn (f z))=color (localSlot hk a hn z) at he
  rw [localMate_original] at he
  exact P.property.2 _ he

@[simp] theorem localRaw_original (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (P : Raw k ell) (hP : IntervalClosed hk a hn P) (z : GramWickSlot n) :
    localSlot hk a hn ((localRaw hk a hn P hP).val z)=P.val (localSlot hk a hn z) :=
  localMate_original hk a hn P hP z

def localNumericLabels (hk : 0 < k) (a : Fin k) (hn : n ≤ k)
    (X : GramWickLabeling k d m) : GramWickLabeling n d m where
  sample i:=X.sample (gramLocalCyclicEdge hk a hn i)
  coordinate c:=X.coordinate (gramLocalCyclicEdge hk a hn c.1,c.2)
  coordinate_distinct i:=X.coordinate_distinct (gramLocalCyclicEdge hk a hn i)

/-- The explicit bound argument is kept for a stable literal split API. -/
abbrev ClosedNumeric (hk : 0 < k) (a : Fin k) (_hn : n ≤ k) (P : Raw k ell) :=
  {L : NumericLabels P d m //
    L.val.1.sample (gramChronologicalEdgeAt hk a n)=L.val.1.sample a}

section Split
variable (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n) (hq0 : 0 < k-n)
  (P : Raw k ell) (hP : IntervalClosed hk a hn P)

abbrev LocalNumeric := {X : GramWickLabeling n d m //
  Wick.PreservesPartition (fun z=>X.numericCoordinate z.1) (localRaw hk a hn P hP)}
abbrev LocalAtRoot (r : Fin m) := {X : LocalNumeric hk a hn P hP (d:=d) (m:=m) //
  X.val.sample (⟨0,hn0⟩ : Fin n)=r}
abbrev SharedNumericData :=
  {D : NumericLabels (oldRaw hk a hn P hP) d m × LocalNumeric hk a hn P hP (d:=d) (m:=m) //
    D.2.val.sample (⟨0,hn0⟩ : Fin n)=D.1.val.1.sample (⟨0,hq0⟩ : Fin (k-n))}

noncomputable def joinNumericLabels (A : GramWickLabeling n d m) (B : GramWickLabeling (k-n) d m) :
    GramWickLabeling k d m where
  sample i:=Sum.elim A.sample B.sample ((gramClosedIntervalEdgeEquiv hk a hn).symm i)
  coordinate c:=Sum.elim (fun e=>A.coordinate (e,c.2)) (fun e=>B.coordinate (e,c.2))
    ((gramClosedIntervalEdgeEquiv hk a hn).symm c.1)
  coordinate_distinct i:=by
    cases h : (gramClosedIntervalEdgeEquiv hk a hn).symm i with
    | inl e=>simpa only [h,Sum.elim_inl] using A.coordinate_distinct e
    | inr e=>simpa only [h,Sum.elim_inr] using B.coordinate_distinct e

@[simp] theorem join_local_sample (A : GramWickLabeling n d m)
    (B : GramWickLabeling (k-n) d m) (i : Fin n) :
    (joinNumericLabels hk a hn A B).sample (gramLocalCyclicEdge hk a hn i)=A.sample i := by
  change Sum.elim A.sample B.sample ((gramClosedIntervalEdgeEquiv hk a hn).symm
    (gramClosedIntervalEdgeEquiv hk a hn (.inl i)))=_
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem join_old_sample (A : GramWickLabeling n d m)
    (B : GramWickLabeling (k-n) d m) (i : Fin (k-n)) :
    (joinNumericLabels hk a hn A B).sample
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) i)=B.sample i := by
  change Sum.elim A.sample B.sample ((gramClosedIntervalEdgeEquiv hk a hn).symm
    (gramClosedIntervalEdgeEquiv hk a hn (.inr i)))=_
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem join_local_coordinate (A : GramWickLabeling n d m)
    (B : GramWickLabeling (k-n) d m) (i : Fin n) (u : Fin 2) :
    (joinNumericLabels hk a hn A B).coordinate (gramLocalCyclicEdge hk a hn i,u)=A.coordinate (i,u) := by
  change Sum.elim (fun e=>A.coordinate (e,u)) (fun e=>B.coordinate (e,u))
    ((gramClosedIntervalEdgeEquiv hk a hn).symm (gramClosedIntervalEdgeEquiv hk a hn (.inl i)))=_
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem join_old_coordinate (A : GramWickLabeling n d m)
    (B : GramWickLabeling (k-n) d m) (i : Fin (k-n)) (u : Fin 2) :
    (joinNumericLabels hk a hn A B).coordinate
      (gramLocalCyclicEdge hk (gramChronologicalEdgeAt hk a n) (Nat.sub_le k n) i,u)=B.coordinate (i,u) := by
  change Sum.elim (fun e=>A.coordinate (e,u)) (fun e=>B.coordinate (e,u))
    ((gramClosedIntervalEdgeEquiv hk a hn).symm (gramClosedIntervalEdgeEquiv hk a hn (.inr i)))=_
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem local_join (A : GramWickLabeling n d m) (B : GramWickLabeling (k-n) d m) :
    localNumericLabels hk a hn (joinNumericLabels hk a hn A B)=A := by
  apply GramWickLabeling.ext
  · funext i;exact join_local_sample hk a hn A B i
  · funext c;exact join_local_coordinate hk a hn A B c.1 c.2

@[simp] theorem old_join (A : GramWickLabeling n d m) (B : GramWickLabeling (k-n) d m) :
    oldNumericLabels hk a hn (joinNumericLabels hk a hn A B)=B := by
  apply GramWickLabeling.ext
  · funext i;exact join_old_sample hk a hn A B i
  · funext c;exact join_old_coordinate hk a hn A B c.1 c.2

theorem join_split (X : GramWickLabeling k d m) :
    joinNumericLabels hk a hn (localNumericLabels hk a hn X) (oldNumericLabels hk a hn X)=X := by
  apply GramWickLabeling.ext
  · funext i
    obtain ⟨z,rfl⟩ := (gramClosedIntervalEdgeEquiv hk a hn).surjective i
    cases z with
    | inl e=>exact join_local_sample hk a hn _ _ e
    | inr e=>exact join_old_sample hk a hn _ _ e
  · funext c
    obtain ⟨z,hz⟩ := (gramClosedIntervalEdgeEquiv hk a hn).surjective c.1
    rcases c with ⟨i,u⟩
    dsimp only at hz
    subst i
    cases z with
    | inl e=>exact join_local_coordinate hk a hn _ _ e u
    | inr e=>exact join_old_coordinate hk a hn _ _ e u

theorem localSlot_numericCoordinate (X : GramWickLabeling k d m) (Y : GramWickLabeling ell d m)
    (hclose : X.sample (gramChronologicalEdgeAt hk a n)=X.sample a) (z : GramWickSlot n) :
    (localNumericLabels hk a hn X).numericCoordinate z.1=
      numericCoordinate X Y (localSlot hk a hn z) := by
  have hs:=gramLocalCyclicFactor_sample_setoid X.pattern.sample hk a hn hclose z.1
  apply Prod.ext
  · exact hs.symm
  · rfl

/-- Both directions retain the SAME original mate on every literal piece. -/
theorem numeric_split_iff (X : GramWickLabeling k d m) (Y : GramWickLabeling ell d m)
    (hclose : X.sample (gramChronologicalEdgeAt hk a n)=X.sample a) :
    Wick.PreservesPartition (numericCoordinate X Y) P↔
      Wick.PreservesPartition (fun z=>(localNumericLabels hk a hn X).numericCoordinate z.1)
        (localRaw hk a hn P hP) ∧
      Wick.PreservesPartition (numericCoordinate (oldNumericLabels hk a hn X) Y) (oldRaw hk a hn P hP) := by
  have hl (z : GramWickSlot n) := localSlot_numericCoordinate hk a hn X Y hclose z
  have ho (z : Slots (k-n) ell) := oldSlot_numericCoordinate hk a hn X Y hclose z
  constructor
  · intro h
    constructor
    · intro z
      change (localNumericLabels hk a hn X).numericCoordinate ((localRaw hk a hn P hP).val z).1=
        (localNumericLabels hk a hn X).numericCoordinate z.1
      rw [hl,hl,localRaw_original]
      exact h (localSlot hk a hn z)
    · exact oldRaw_preserves_numericLabels hk a hn P hP X Y hclose h
  · rintro ⟨hL,hO⟩
    have hlocal (z : GramWickSlot n) :
        numericCoordinate X Y (P.val (localSlot hk a hn z))=numericCoordinate X Y (localSlot hk a hn z) := by
      rw [←localRaw_original,←hl,←hl]
      exact hL z
    have hold (z : Slots (k-n) ell) :
        numericCoordinate X Y (P.val (oldSlot hk a hn z))=numericCoordinate X Y (oldSlot hk a hn z) := by
      rw [←oldRaw_original,←ho,←ho]
      exact hO z
    intro z
    by_cases hi : intervalHit hk a hn z
    · obtain ⟨w,rfl⟩ := (localSlot_range_iff hk a hn z).mpr hi
      exact hlocal w
    · obtain ⟨w,rfl⟩ := (oldSlot_range_iff hk a hn z).mpr hi
      exact hold w

noncomputable def splitClosedNumeric (L : ClosedNumeric hk a hn P (d:=d) (m:=m)) :
    SharedNumericData hk a hn hn0 hq0 P hP (d:=d) (m:=m) := by
  let X:=L.val.val.1
  let Y:=L.val.val.2
  have hs:=(numeric_split_iff hk a hn P hP X Y L.property).mp L.val.property
  refine ⟨(⟨(oldNumericLabels hk a hn X,Y),hs.2⟩,
    ⟨localNumericLabels hk a hn X,hs.1⟩),?_⟩
  change X.sample (gramChronologicalEdgeAt hk a 0)=
    X.sample (gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n) 0)
  rw [gramChronologicalEdgeAt_zero,gramChronologicalEdgeAt_zero]
  exact L.property.symm

noncomputable def joinClosedNumeric (D : SharedNumericData hk a hn hn0 hq0 P hP (d:=d) (m:=m)) :
    ClosedNumeric hk a hn P (d:=d) (m:=m) := by
  let X:=joinNumericLabels hk a hn D.val.2.val D.val.1.val.1
  let Y:=D.val.1.val.2
  have hclose : X.sample (gramChronologicalEdgeAt hk a n)=X.sample a := by
    have hs:=join_local_sample hk a hn D.val.2.val D.val.1.val.1 (⟨0,hn0⟩ : Fin n)
    have ho:=join_old_sample hk a hn D.val.2.val D.val.1.val.1 (⟨0,hq0⟩ : Fin (k-n))
    change X.sample (gramChronologicalEdgeAt hk a 0)=D.val.2.val.sample ⟨0,hn0⟩ at hs
    change X.sample (gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a n) 0)=
      D.val.1.val.1.sample ⟨0,hq0⟩ at ho
    rw [gramChronologicalEdgeAt_zero] at hs ho
    exact ho.trans (D.property.symm.trans hs.symm)
  refine ⟨⟨(X,Y),?_⟩,hclose⟩
  apply (numeric_split_iff hk a hn P hP X Y hclose).mpr
  simpa only [X,local_join,old_join] using And.intro D.val.2.property D.val.1.property

noncomputable def closedNumericSharedRootEquiv :
    ClosedNumeric hk a hn P (d:=d) (m:=m)≃SharedNumericData hk a hn hn0 hq0 P hP (d:=d) (m:=m) where
  toFun:=splitClosedNumeric hk a hn hn0 hq0 P hP
  invFun:=joinClosedNumeric hk a hn hn0 hq0 P hP
  left_inv L:=by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact join_split hk a hn L.val.val.1
    · rfl
  right_inv D:=by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · exact old_join hk a hn D.val.2.val D.val.1.val.1
      · rfl
    · apply Subtype.ext
      exact local_join hk a hn D.val.2.val D.val.1.val.1

noncomputable def sharedNumericFiberEquiv :
    SharedNumericData hk a hn hn0 hq0 P hP (d:=d) (m:=m)≃
      ΣO : NumericLabels (oldRaw hk a hn P hP) d m,
        LocalAtRoot hk a hn hn0 P hP (d:=d) (m:=m) (O.val.1.sample ⟨0,hq0⟩) where
  toFun D:=⟨D.val.1,⟨D.val.2,D.property⟩⟩
  invFun D:=⟨(D.1,D.2.val),D.2.property⟩
  left_inv D:=by cases D;rfl
  right_inv D:=by cases D;rfl

noncomputable local instance numericFamilyFintype (q r d m : ℕ) (Q : Raw q r) :
    Fintype (NumericLabels Q d m) := Fintype.ofFinite _
noncomputable local instance closedNumericFintype :
    Fintype (ClosedNumeric hk a hn P (d:=d) (m:=m)) := Fintype.ofFinite _
noncomputable local instance localRootFintype (r : Fin m) :
    Fintype (LocalAtRoot hk a hn hn0 P hP (d:=d) (m:=m) r) := Fintype.ofFinite _

/-- Exact arbitrary SIGNED retained numerical weight, with both old traces
still coupled. The shared root is counted ONCE. The local scalar is its
explicit finite numerical fiber, never an assumed aggregate count. -/
theorem closedNumeric_shared_root_mass
    (K : NumericLabels (oldRaw hk a hn P hP) d m→ℝ) :
    (∑L : ClosedNumeric hk a hn P (d:=d) (m:=m),
      K (splitClosedNumeric hk a hn hn0 hq0 P hP L).val.1)=
      ∑O : NumericLabels (oldRaw hk a hn P hP) d m,
        (Nat.card (LocalAtRoot hk a hn hn0 P hP (d:=d) (m:=m) (O.val.1.sample ⟨0,hq0⟩)) : ℝ)*K O := by
  let E : ClosedNumeric hk a hn P (d:=d) (m:=m)≃
      (ΣO : NumericLabels (oldRaw hk a hn P hP) d m,
        LocalAtRoot hk a hn hn0 P hP (d:=d) (m:=m) (O.val.1.sample ⟨0,hq0⟩)) :=
    (closedNumericSharedRootEquiv hk a hn hn0 hq0 P hP (d:=d) (m:=m)).trans
      (sharedNumericFiberEquiv hk a hn hn0 hq0 P hP (d:=d) (m:=m))
  calc
    _=∑D : (ΣO : NumericLabels (oldRaw hk a hn P hP) d m,
        LocalAtRoot hk a hn hn0 P hP (d:=d) (m:=m) (O.val.1.sample ⟨0,hq0⟩)),K D.1 :=
      E.sum_comp (fun D=>K D.1)
    _=_ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro O _
      change (∑_y : LocalAtRoot hk a hn hn0 P hP (d:=d) (m:=m)
        (O.val.1.sample ⟨0,hq0⟩),K O)=_
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]

end Split

private theorem sharedRoot_sum_fintype_transport {X Y : Type*}
    {FX GX : Fintype X} {FY GY : Fintype Y} (f : X→ℝ) (g : Y→ℝ)
    (h : (∑x∈@Finset.univ X FX,f x)=∑y∈@Finset.univ Y FY,g y) :
    (∑x∈@Finset.univ X GX,f x)=∑y∈@Finset.univ Y GY,g y := by
  have hx : FX=GX := Subsingleton.elim _ _
  have hy : FY=GY := Subsingleton.elim _ _
  cases hx
  cases hy
  exact h

section LeadingClosure
variable (hk : 0 < k) (a : Fin k) (hn : n ≤ k) (hn0 : 0 < n)
  (P : Raw k ell) (hP : IntervalClosed hk a hn P)
  (g : GramWickPattern n) (W : GramPatternPairing g)
  (hraw : W.val=localRaw hk a hn P hP) (hδ : gramDimensionDeficit g=0)

include hn hn0 hP g W hraw hδ in
/-- Genuine leading root connection DERIVES the numerical seam equality.
It is not appended as a new guard to the actual upper numerical family. -/
theorem leading_numeric_closing
    (X : GramWickLabeling k d m) (Y : GramWickLabeling ell d m)
    (hc : Wick.PreservesPartition (numericCoordinate X Y) P) :
    X.sample (gramChronologicalEdgeAt hk a n)=X.sample a := by
  let A : Fin (n+1)→ Fin m:=fun i=>X.sample (gramChronologicalEdgeAt hk a i.val)
  have hfactor (f : GramTraceFactor n) :
      X.sample (gramFactorSample (gramLocalCyclicFactor hk a hn f))=
        A (gramFactorOpenedSample f) := by
    rcases f with ⟨e,u⟩
    fin_cases u
    · rfl
    · rfl
    · change X.sample (nextIndex (gramChronologicalEdgeAt hk a e.val))=
        X.sample (gramChronologicalEdgeAt hk a (e.val+1))
      rw [gramChronologicalEdgeAt_next]
    · change X.sample (nextIndex (gramChronologicalEdgeAt hk a e.val))=
        X.sample (gramChronologicalEdgeAt hk a (e.val+1))
      rw [gramChronologicalEdgeAt_next]
  have hle : gramOpenedSampleSetoid (localRaw hk a hn P hP) ≤ Setoid.ker A := by
    apply Setoid.eqvGen_le
    intro s t hh
    cases hh with
    | mate z=>
      change A (gramFactorOpenedSample ((localRaw hk a hn P hP).val z).1)=
        A (gramFactorOpenedSample z.1)
      rw [←hfactor,←hfactor]
      have hp:=hc (localSlot hk a hn z)
      rw [←localRaw_original] at hp
      exact congrArg Prod.fst hp
  have hr:=gramOpenedSample_root_connected_of_zero_deficit g W hn0 hδ
  rw [hraw] at hr
  have he:=hle hr
  change X.sample (gramChronologicalEdgeAt hk a 0)=X.sample (gramChronologicalEdgeAt hk a n) at he
  rw [gramChronologicalEdgeAt_zero] at he
  exact he.symm

/-- ALL original actual numerical labels are included. Closing is proved
from the actual leading matching, not supplied as a selector premise. -/
noncomputable def leadingNumericClosedEquiv :
    NumericLabels P d m≃ClosedNumeric hk a hn P (d:=d) (m:=m) where
  toFun L:=⟨L,leading_numeric_closing hk a hn hn0 P hP g W hraw hδ L.val.1 L.val.2 L.property⟩
  invFun L:=L.val
  left_inv L:=rfl
  right_inv L:=by apply Subtype.ext;rfl

noncomputable def leadingOldNumeric (hq0 : 0 < k-n) (L : NumericLabels P d m) :
    NumericLabels (oldRaw hk a hn P hP) d m :=
  (splitClosedNumeric hk a hn hn0 hq0 P hP
    (leadingNumericClosedEquiv hk a hn hn0 P hP g W hraw hδ L)).val.1

/-- Exact actual full-family shared-root mass for any retained SIGNED
weight. In particular that weight may retain the survivor/canonical-cut
metadata transported in the preceding actual anchor leaf. -/
theorem leadingNumeric_shared_root_mass (hq0 : 0 < k-n)
    (K : NumericLabels (oldRaw hk a hn P hP) d m→ℝ) :
    (∑L : NumericLabels P d m, K (leadingOldNumeric hk a hn hn0 P hP g W hraw hδ hq0 L))=
      ∑O : NumericLabels (oldRaw hk a hn P hP) d m,
        (Nat.card (LocalAtRoot hk a hn hn0 P hP (d:=d) (m:=m) (O.val.1.sample ⟨0,hq0⟩)) : ℝ)*K O := by
  calc
    _=∑C : ClosedNumeric hk a hn P (d:=d) (m:=m),
        K (splitClosedNumeric hk a hn hn0 hq0 P hP C).val.1 :=
      (leadingNumericClosedEquiv hk a hn hn0 P hP g W hraw hδ).sum_comp
        (fun C=>K (splitClosedNumeric hk a hn hn0 hq0 P hP C).val.1)
    _=_ := sharedRoot_sum_fintype_transport _ _
      (closedNumeric_shared_root_mass hk a hn hn0 hq0 P hP K)

/-- Exact Gaussian powers, with the shared root counted once and BOTH
old traces still in the retained numerical kernel. d=0/m=0 are allowed. -/
theorem leadingNumeric_shared_root_normalized_mass (hq0 : 0 < k-n)
    (K : NumericLabels (oldRaw hk a hn P hP) d m→ℝ) :
    ((∑L : NumericLabels P d m,K (leadingOldNumeric hk a hn hn0 P hP g W hraw hδ hq0 L))*
      (d : ℝ)⁻¹^(2*(k+ell)))=
      ∑O : NumericLabels (oldRaw hk a hn P hP) d m,
        ((Nat.card (LocalAtRoot hk a hn hn0 P hP (d:=d) (m:=m)
          (O.val.1.sample ⟨0,hq0⟩)) : ℝ)*(d : ℝ)⁻¹^(2*n))*
            (K O*(d : ℝ)⁻¹^(2*((k-n)+ell))) := by
  rw [leadingNumeric_shared_root_mass hk a hn hn0 P hP g W hraw hδ hq0 K]
  have he : 2*(k+ell)=2*n+2*((k-n)+ell) := by omega
  rw [he,pow_add,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro O _
  ring

end LeadingClosure
end EllipsoidFitting.Graph.CompressedLiftGram.TwoTraceLeading

end
