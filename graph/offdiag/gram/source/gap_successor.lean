import graph.offdiag.gram.ordered.whole_sample_erasure
import graph.offdiag.gram.ordered.unit_rebuild
import graph.offdiag.gram.original.singleton_mark_transport
import graph.offdiag.gram.intrinsic.tagged_core_ports

/-!
# Gap successor

This module collects the following parts, each in its own section:

- `aligned_unit_rebuild`: The actual aligned first unit has the canonical UnitInsert chart
- `cyclic_rank`: Chronological ranks of the retained original source spine
- `cyclic_gaps`: Exact lengths of consecutive original source gaps
- `gap_layout`: Literal consecutive source-gap layout
- `gap_successor`: Source-gap successor and confinement in original chronology
-/

/-! ## `aligned_unit_rebuild` -/

section

/-! # The actual aligned first unit has the canonical UnitInsert chart

The complete leading interval and fresh orientation are derived from the
same original matching. The predecessor is determined by the literal
positive starting position. Empty decoration and positive decoration
share one actual reconstruction statement.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

/-- A whole original offcore sample unit reconstructs through UnitInsert
at its determined predecessor, without supplying a local word, an old
minimum, a fresh orientation, or a desired reconstruction as a premise. -/
theorem exists_gramSourceAlignedUnit_rebuild {k : ℕ}
    (A : GramMinimalConfiguration k) (hk : 0 < k) (a : Fin k) (ha : 0 < a.val)
    (B : GramIntrinsicCleanBlocks A.1)
    (hBS : (gramIntrinsicDamagedGraph A.1).Adj
      (.inr (.inl B)) (.inl (Quotient.mk A.1.sample a)))
    (hB : GramIntrinsicBridgeCore A.1 (.inr (.inl B)))
    (hS : ¬GramIntrinsicBridgeCore A.1 (.inl (Quotient.mk A.1.sample a)))
    (I : GramWholeOffcoreSampleInterval A.1 hk a (.inl B))
    (hstart : I.start=a) (hwrap : a.val+I.length < k) :
    ∃ q : ℕ,∃ hq : 0 < q,∃ hlen : q+(I.length+1)=k,∃ j : Fin q,
      j.val+1=a.val ∧ ∃ C : GramCompleteOffcoreUnit (I.length+1),
        ∃ Q : GramMinimalConfiguration q,
          gramMinimalConfigurationLengthEquiv hlen
            (gramOrderedUnitInsert hq j (I.length+1) C Q)=A := by
  by_cases hz : I.length=0
  · rcases I with ⟨n,hnlt,b,hedges,hroot,hcl⟩
    change n=0 at hz
    subst n
    let J : GramWholeOffcoreSampleInterval A.1 hk a (.inl B) :=
      ⟨0,hnlt,b,hedges,hroot,hcl⟩
    obtain ⟨q,hq,hlen,j,hj,π,Q,hrec⟩ := gramOrderedWholeSample_empty_unit_record
      A hk a ha B hBS hB hS J rfl hstart
    refine ⟨q,hq,hlen,j,hj,(π,()),Q,?_⟩
    exact (gramOrderedUnitInsert_empty_operation hq hlen j π Q).trans hrec
  have hn0 : 0 < I.length := by omega
  let i : Fin (k-I.length) := ⟨a.val,by omega⟩
  have hi : 0 < i.val := ha
  have halign : I.start=gramOrderedLeadingStart hk (Nat.le_of_lt I.length_lt) hn0
      (Nat.sub_pos_of_lt I.length_lt) i := by
    rw [hstart]
    apply Fin.ext
    change a.val=if a.val=0 then k-I.length else a.val
    rw [ite_eq_right (by omega : ¬a.val=0)]
  obtain ⟨q,hq,hlen,j,hj,π,Q,hE,hrec⟩ := gramOrderedWholeSample_unit_record
    A hk a B hBS hB hS I hn0 i halign hi
  let P := gramOrderedWholeSampleLeadingWord A hk a B hBS hB hS I hn0
  refine ⟨q,hq,by omega,j,hj,(π,gramRootedLeadingWordOfSlice hn0 P),Q,?_⟩
  have he := gramOrderedUnitInsert_two_operations hk (Nat.le_of_lt I.length_lt)
    hn0 hq hlen i j hj π P Q
  exact he.trans hrec

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cyclic_rank` -/

section

/-! # Chronological ranks of the retained original source spine

After rotating an actual embedded source root to zero, a cyclic-order
preserving source embedding is strictly increasing in the original
chronological index. This retains the literal gaps between source ports.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

def gramOriginalSourceRootIndex {n k : ℕ} (f : Fin n ↪ Fin k) (r i : Fin n) : Fin k :=
  (finCycle (f r)).symm (f i)

 theorem gramOriginalSourceRootIndex_root_val {n k : ℕ}
    (f : Fin n ↪ Fin k) (r : Fin n) : (gramOriginalSourceRootIndex f r r).val=0 := by
  let : NeZero k := NeZero.of_pos (f r).pos
  have h : gramOriginalSourceRootIndex f r r=0 := by
    change f r-f r=0
    exact sub_self _
  rw [h]
  rfl

 theorem gramOriginalSourceRootIndex_preserves_lt {n k : ℕ}
    (f : Fin n ↪ Fin k) (hf : GramCyclicOrderPreserving f)
    (r i j : Fin n) (h : sbtw r i j) :
    gramOriginalSourceRootIndex f r i< gramOriginalSourceRootIndex f r j := by
  let : NeZero k := NeZero.of_pos (f r).pos
  have he : (finCycle (f r)).symm=finCycle (-(f r)) := by
    apply Equiv.ext
    intro a
    change a-f r=a+(-(f r))
    exact sub_eq_add_neg _ _
  have hrot := gramFinCycle_preserves_cyclic_order (-(f r)) _ _ _ (hf _ _ _ h)
  rw [←he] at hrot
  change sbtw (gramOriginalSourceRootIndex f r r)
    (gramOriginalSourceRootIndex f r i) (gramOriginalSourceRootIndex f r j) at hrot
  have hz := gramOriginalSourceRootIndex_root_val f r
  simp only [Fin.sbtw_iff,Fin.lt_def] at hrot ⊢
  omega

 theorem gramOriginalSourceRootIndex_strictMono {n k : ℕ}
    (f : Fin n ↪ Fin k) (hf : GramCyclicOrderPreserving f) (hn : 0< n) :
    StrictMono (fun i : Fin n => (gramOriginalSourceRootIndex f (⟨0,hn⟩ : Fin n) i).val) := by
  intro i j hij
  let r : Fin n := ⟨0,hn⟩
  change (gramOriginalSourceRootIndex f r i).val<(gramOriginalSourceRootIndex f r j).val
  have hr : r.val=0 := rfl
  by_cases hi : i=r
  · subst i
    have hz := gramOriginalSourceRootIndex_root_val f r
    have hne : gramOriginalSourceRootIndex f r j≠gramOriginalSourceRootIndex f r r := by
      intro h
      have he : j=r := f.injective ((finCycle (f r)).symm.injective h)
      have hv := congrArg (fun t : Fin n => t.val) he
      have hr : r.val=0 := rfl
      omega
    have hvne : (gramOriginalSourceRootIndex f r j).val≠0 := by
      intro h
      apply hne
      apply Fin.ext
      omega
    rw [hz]
    exact Nat.pos_of_ne_zero hvne
  · have hi0 : 0 < i.val := by
      apply Nat.pos_of_ne_zero
      intro h
      exact hi (Fin.ext (h.trans hr.symm))
    have hri : r < i := by
      change r.val < i.val
      rw [hr]
      exact hi0
    have h : sbtw r i j := Fin.sbtw_iff.mpr (Or.inl ⟨hri,hij⟩)
    exact gramOriginalSourceRootIndex_preserves_lt f hf r i j h

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `cyclic_gaps` -/

section

/-! # Exact lengths of consecutive original source gaps

A strictly increasing list of original source positions gives positive
cyclic gap lengths whose sum is exactly the original trace length. The
last gap retains the wrap through the original root.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 def gramOriginalSourceGapLength {n k : ℕ} (f : Fin n→ Fin k) (i : Fin n) : ℕ :=
  (f (nextIndex i)).val+(if (nextIndex i).val=0 then k else 0)-(f i).val

 theorem gramOriginalSourceGapLength_pos {n k : ℕ} (f : Fin n→ Fin k)
    (hf : StrictMono f) (i : Fin n) : 0< gramOriginalSourceGapLength f i := by
  unfold gramOriginalSourceGapLength
  by_cases hw : (nextIndex i).val=0
  · simp only [hw,ite_true]
    have hi := (f i).isLt
    omega
  · simp only [hw,ite_false,Nat.add_zero]
    have hstep : (nextIndex i).val=i.val+1 := by
      change (i.val+1)%n=i.val+1
      apply Nat.mod_eq_of_lt
      by_contra hnot
      have hi := i.isLt
      have hlast : i.val+1=n := by omega
      have hz : (nextIndex i).val=0 := by
        change (i.val+1)%n=0
        rw [hlast,Nat.mod_self]
      exact hw hz
    have hij : i < nextIndex i := by
      change i.val < (nextIndex i).val
      rw [hstep]
      omega
    have hfi : (f i).val < (f (nextIndex i)).val := hf hij
    omega

 theorem sum_gramOriginalSourceGapLength {n k : ℕ} (hn : 0< n)
    (f : Fin n→ Fin k) (hf : StrictMono f) :
    (∑i : Fin n,gramOriginalSourceGapLength f i)=k := by
  have hbound (i : Fin n) :
      (f i).val≤(f (nextIndex i)).val+(if (nextIndex i).val=0 then k else 0) := by
    have h := gramOriginalSourceGapLength_pos f hf i
    unfold gramOriginalSourceGapLength at h
    omega
  have hadd (i : Fin n) :
      gramOriginalSourceGapLength f i+(f i).val=
        (f (nextIndex i)).val+(if (nextIndex i).val=0 then k else 0) :=
    Nat.sub_add_cancel (hbound i)
  have hnext := Equiv.sum_comp (gramSuccessorEquiv n) (fun i : Fin n => (f i).val)
  change (∑i : Fin n,(f (nextIndex i)).val)=(∑i : Fin n,(f i).val) at hnext
  have hwrap : (∑i : Fin n,if (nextIndex i).val=0 then k else 0)=k := by
    calc
      _=(∑i : Fin n,if i.val=0 then k else 0) :=
        Equiv.sum_comp (gramSuccessorEquiv n) (fun i : Fin n => if i.val=0 then k else 0)
      _=k := by
        let r : Fin n := ⟨0,hn⟩
        have hz (i : Fin n) : i.val=0 ↔ i=r := by
          constructor
          · intro h
            exact Fin.ext h
          · intro h
            rw [h]
        simp only [hz]
        simp
  have hsum :
      (∑i : Fin n,gramOriginalSourceGapLength f i)+(∑i : Fin n,(f i).val)=
        (∑i : Fin n,(f (nextIndex i)).val)+
          (∑i : Fin n,if (nextIndex i).val=0 then k else 0) := by
    calc
      _=(∑ i : Fin n, (gramOriginalSourceGapLength f i + (f i).val)) :=
        (Finset.sum_add_distrib).symm
      _=(∑ i : Fin n, ((f (nextIndex i)).val + (if (nextIndex i).val=0 then k else 0))) :=
        Finset.sum_congr rfl (fun i _ => hadd i)
      _=_ := Finset.sum_add_distrib
  rw [hnext,hwrap] at hsum
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_layout` -/

section

/-! # Literal consecutive source-gap layout

For a chronological source vector starting at the original root, every
original edge lies in exactly one half-open consecutive source gap. The
layout retains original indices and includes the final gap at the root.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 def gramOriginalSourceGapEnd {n k : ℕ} (f : Fin n → Fin k) (i : Fin n) : ℕ :=
  if (nextIndex i).val = 0 then k else (f (nextIndex i)).val

 theorem gramOriginalSourceGapLength_eq_end {n k : ℕ} (hn : 0 < n)
    (f : Fin n → Fin k) (hzero : (f ⟨0,hn⟩).val = 0) (i : Fin n) :
    gramOriginalSourceGapLength f i = gramOriginalSourceGapEnd f i - (f i).val := by
  unfold gramOriginalSourceGapLength gramOriginalSourceGapEnd
  by_cases hw : (nextIndex i).val = 0
  · have he : nextIndex i = ⟨0,hn⟩ := Fin.ext hw
    simp only [ite_true,he,hzero,Nat.zero_add]
  · simp only [hw,ite_false,Nat.add_zero]

 theorem gramOriginalSourceGapEnd_le {n k : ℕ} (f : Fin n → Fin k) (i : Fin n) :
    gramOriginalSourceGapEnd f i ≤ k := by
  unfold gramOriginalSourceGapEnd
  split_ifs
  · exact le_rfl
  · exact (f (nextIndex i)).isLt.le

 theorem gramOriginalSourceGapEnd_le_of_lt {n k : ℕ}
    (f : Fin n → Fin k) (hf : StrictMono f) {i j : Fin n} (hij : i < j) :
    gramOriginalSourceGapEnd f i ≤ (f j).val := by
  have hi := i.isLt
  have hj := j.isLt
  have hv : i.val < j.val := hij
  have hbound : i.val + 1 < n := by omega
  have hnext : (nextIndex i).val = i.val + 1 := Nat.mod_eq_of_lt hbound
  have hw : (nextIndex i).val ≠ 0 := by omega
  have hle : nextIndex i ≤ j := by
    change (nextIndex i).val ≤ j.val
    omega
  simp only [gramOriginalSourceGapEnd,ite_eq_right hw]
  exact Fin.le_def.mp (hf.monotone hle)

 def gramOriginalSourceGapEdge {n k : ℕ} (hn : 0 < n)
    (f : Fin n → Fin k) (_hf : StrictMono f) (hzero : (f ⟨0,hn⟩).val = 0)
    (i : Fin n) (j : Fin (gramOriginalSourceGapLength f i)) : Fin k :=
  ⟨(f i).val + j.val,by
    have hj := j.isLt
    have hl := gramOriginalSourceGapLength_eq_end hn f hzero i
    have he := gramOriginalSourceGapEnd_le f i
    omega⟩

 @[simp] theorem gramOriginalSourceGapEdge_val {n k : ℕ} (hn : 0 < n)
    (f : Fin n → Fin k) (hf : StrictMono f) (hzero : (f ⟨0,hn⟩).val = 0)
    (i : Fin n) (j : Fin (gramOriginalSourceGapLength f i)) :
    (gramOriginalSourceGapEdge hn f hf hzero i j).val = (f i).val + j.val := rfl

 theorem gramOriginalSourceGapEdge_lt_end {n k : ℕ} (hn : 0 < n)
    (f : Fin n → Fin k) (hf : StrictMono f) (hzero : (f ⟨0,hn⟩).val = 0)
    (i : Fin n) (j : Fin (gramOriginalSourceGapLength f i)) :
    (gramOriginalSourceGapEdge hn f hf hzero i j).val < gramOriginalSourceGapEnd f i := by
  have hj := j.isLt
  have hl := gramOriginalSourceGapLength_eq_end hn f hzero i
  change (f i).val + j.val < _
  omega

 theorem gramOriginalSourceGapEdge_separated {n k : ℕ} (hn : 0 < n)
    (f : Fin n → Fin k) (hf : StrictMono f) (hzero : (f ⟨0,hn⟩).val = 0)
    {i j : Fin n} (hij : i < j)
    (a : Fin (gramOriginalSourceGapLength f i)) (b : Fin (gramOriginalSourceGapLength f j)) :
    gramOriginalSourceGapEdge hn f hf hzero i a < gramOriginalSourceGapEdge hn f hf hzero j b := by
  have ha := gramOriginalSourceGapEdge_lt_end hn f hf hzero i a
  have he := gramOriginalSourceGapEnd_le_of_lt f hf hij
  change (f i).val + a.val < (f j).val + b.val
  change (f i).val + a.val < _ at ha
  omega

 theorem gramOriginalSourceGapEdge_injective {n k : ℕ} (hn : 0 < n)
    (f : Fin n → Fin k) (hf : StrictMono f) (hzero : (f ⟨0,hn⟩).val = 0) :
    Function.Injective (fun x : Σ i : Fin n,Fin (gramOriginalSourceGapLength f i) =>
      gramOriginalSourceGapEdge hn f hf hzero x.1 x.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  by_cases he : i = j
  · subst j
    have hv := congrArg Fin.val h
    change (f i).val + a.val = (f i).val + b.val at hv
    have hab : a = b := Fin.ext (Nat.add_left_cancel hv)
    subst b
    rfl
  · rcases lt_or_gt_of_ne he with hij|hji
    · exact False.elim ((ne_of_lt (gramOriginalSourceGapEdge_separated hn f hf hzero hij a b)) h)
    · exact False.elim ((ne_of_gt (gramOriginalSourceGapEdge_separated hn f hf hzero hji b a)) h)

 noncomputable def gramOriginalSourceGapLayout {n k : ℕ} (hn : 0 < n)
    (f : Fin n → Fin k) (hf : StrictMono f) (hzero : (f ⟨0,hn⟩).val = 0) :
    (Σ i : Fin n,Fin (gramOriginalSourceGapLength f i)) ≃ Fin k :=
  Equiv.ofBijective (fun x => gramOriginalSourceGapEdge hn f hf hzero x.1 x.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨gramOriginalSourceGapEdge_injective hn f hf hzero,by
        simpa only [Fintype.card_sigma,Fintype.card_fin] using
          sum_gramOriginalSourceGapLength hn f hf⟩)

 @[simp] theorem gramOriginalSourceGapLayout_apply {n k : ℕ} (hn : 0 < n)
    (f : Fin n → Fin k) (hf : StrictMono f) (hzero : (f ⟨0,hn⟩).val = 0)
    (i : Fin n) (j : Fin (gramOriginalSourceGapLength f i)) :
    gramOriginalSourceGapLayout hn f hf hzero ⟨i,j⟩ =
      gramOriginalSourceGapEdge hn f hf hzero i j := rfl

 @[simp] theorem gramOriginalSourceGapEdge_zero {n k : ℕ} (hn : 0 < n)
    (f : Fin n → Fin k) (hf : StrictMono f) (hzero : (f ⟨0,hn⟩).val = 0) (i : Fin n) :
    gramOriginalSourceGapEdge hn f hf hzero i ⟨0,gramOriginalSourceGapLength_pos f hf i⟩ = f i := by
  apply Fin.ext
  simp

/-- No gap interior contains another retained source. -/
 theorem gramOriginalSourceGapEdge_eq_source_iff {n k : ℕ} (hn : 0 < n)
    (f : Fin n → Fin k) (hf : StrictMono f) (hzero : (f ⟨0,hn⟩).val = 0)
    (i : Fin n) (a : Fin (gramOriginalSourceGapLength f i)) (j : Fin n) :
    gramOriginalSourceGapEdge hn f hf hzero i a = f j ↔ i = j ∧ a.val = 0 := by
  constructor
  · intro h
    have hz := gramOriginalSourceGapEdge_zero hn f hf hzero j
    have hh := @gramOriginalSourceGapEdge_injective n k hn f hf hzero
      ⟨i,a⟩ ⟨j,⟨0,gramOriginalSourceGapLength_pos f hf j⟩⟩ (h.trans hz.symm)
    have hij : i = j := congrArg Sigma.fst hh
    subst j
    have hv := congrArg Fin.val h
    change (f i).val + a.val = (f i).val at hv
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,ha⟩
    apply Fin.ext
    change (f i).val + a.val = (f i).val
    omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_successor` -/

section

/-! # Source-gap successor and confinement in original chronology

The literal gap layout intertwines local successors with the original
trace successor. An interval crossing no retained source cannot move to
a different gap. These are geometric facts about original edge indices.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {n k : ℕ} (hn : 0 < n) (f : Fin n → Fin k) (hf : StrictMono f)
variable (hzero : (f ⟨0,hn⟩).val = 0)

 theorem gramOriginalSourceGapEdge_next_interior (i : Fin n)
    (a : Fin (gramOriginalSourceGapLength f i)) (ha : a.val + 1 < gramOriginalSourceGapLength f i) :
    nextIndex (gramOriginalSourceGapEdge hn f hf hzero i a) =
      gramOriginalSourceGapEdge hn f hf hzero i ⟨a.val + 1,ha⟩ := by
  have hh := gramOriginalSourceGapEdge_lt_end hn f hf hzero i ⟨a.val + 1,ha⟩
  have he := gramOriginalSourceGapEnd_le f i
  change (f i).val + (a.val + 1) < _ at hh
  apply Fin.ext
  change ((f i).val + a.val + 1) % k = (f i).val + (a.val + 1)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

 theorem gramOriginalSourceGapEdge_next_last (i : Fin n)
    (a : Fin (gramOriginalSourceGapLength f i)) (ha : a.val + 1 = gramOriginalSourceGapLength f i) :
    nextIndex (gramOriginalSourceGapEdge hn f hf hzero i a) = f (nextIndex i) := by
  have hp := gramOriginalSourceGapLength_pos f hf i
  have hl := gramOriginalSourceGapLength_eq_end hn f hzero i
  have he : (f i).val + a.val + 1 = gramOriginalSourceGapEnd f i := by omega
  apply Fin.ext
  change ((f i).val + a.val + 1) % k = (f (nextIndex i)).val
  rw [he]
  by_cases hw : (nextIndex i).val = 0
  · have hz : nextIndex i = ⟨0,hn⟩ := Fin.ext hw
    simp [gramOriginalSourceGapEnd,hz,hzero]
  · simp only [gramOriginalSourceGapEnd,ite_eq_right hw]
    exact Nat.mod_eq_of_lt (f (nextIndex i)).isLt

 noncomputable def gramOriginalSourceGapIndex (x : Fin k) : Fin n :=
  ((gramOriginalSourceGapLayout hn f hf hzero).symm x).1

 theorem gramOriginalSourceGapIndex_bounds (x : Fin k) :
    (f (gramOriginalSourceGapIndex hn f hf hzero x)).val ≤ x.val ∧
      x.val < gramOriginalSourceGapEnd f (gramOriginalSourceGapIndex hn f hf hzero x) := by
  let a := (gramOriginalSourceGapLayout hn f hf hzero).symm x
  have hx : gramOriginalSourceGapEdge hn f hf hzero a.1 a.2 = x :=
    (gramOriginalSourceGapLayout hn f hf hzero).apply_symm_apply x
  have hb := gramOriginalSourceGapEdge_lt_end hn f hf hzero a.1 a.2
  change (f a.1).val ≤ x.val ∧ x.val < gramOriginalSourceGapEnd f a.1
  constructor
  · rw [←hx]
    change (f a.1).val ≤ (f a.1).val + a.2.val
    omega
  · rwa [hx] at hb

 theorem gramOriginalSourceGapIndex_monotone :
    Monotone (gramOriginalSourceGapIndex hn f hf hzero) := by
  intro x y hxy
  have hx := gramOriginalSourceGapIndex_bounds hn f hf hzero x
  have hy := gramOriginalSourceGapIndex_bounds hn f hf hzero y
  apply le_of_not_gt
  intro hi
  have he := gramOriginalSourceGapEnd_le_of_lt f hf hi
  have hv : x.val ≤ y.val := hxy
  omega

/-- If no actual source starts between two original positions, they lie
in the same literal consecutive source gap. -/
 theorem gramOriginalSourceGapIndex_eq_of_no_source (x y : Fin k) (hxy : x ≤ y)
    (hno : ∀ i : Fin n, x < f i → f i ≤ y → False) :
    gramOriginalSourceGapIndex hn f hf hzero x = gramOriginalSourceGapIndex hn f hf hzero y := by
  have hle := gramOriginalSourceGapIndex_monotone hn f hf hzero hxy
  apply le_antisymm hle
  by_contra hnot
  have hi := lt_of_not_ge hnot
  have hx := gramOriginalSourceGapIndex_bounds hn f hf hzero x
  have hy := gramOriginalSourceGapIndex_bounds hn f hf hzero y
  have he := gramOriginalSourceGapEnd_le_of_lt f hf hi
  apply hno (gramOriginalSourceGapIndex hn f hf hzero y)
  · change x.val < (f (gramOriginalSourceGapIndex hn f hf hzero y)).val
    omega
  · exact hy.1

end
end EllipsoidFitting.Graph.CompressedLiftGram

end
