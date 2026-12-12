import graph.offdiag.gram.ordered.singleton_fiber
import graph.offdiag.gram.ordered.unit_rebuild
import graph.offdiag.gram.ordered.leading
import graph.offdiag.gram.whole.sample_unit_weight
import graph.offdiag.gram.adjacent_closed_intervals
import graph.offdiag.gram.one_edge_loop_weight

/-!
# Whole sample erasure

This module collects the following parts, each in its own section:

- `unit_fiber`: The original fresh sample fiber determines a unit's length
- `whole_sample_erasure`: An actual whole sample unit has an ordered singleton exterior
-/

/-! ## `unit_fiber` -/

section

/-! # The original fresh sample fiber determines a unit's length

The actual generated sample relation has an attained maximum at the
outgoing fresh edge, even when its leading decoration is empty. Thus two
concrete units with the same original output and predecessor cannot have
different lengths. This supplies a local uniqueness test without erasure
histories or independent boundary data.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

abbrev GramSampleFiberMaximum {k : ℕ} (A : GramMinimalConfiguration k)
    (a : Fin k) (N : ℕ) : Prop :=
  (∃x : Fin k,A.1.sample.r a x ∧ x.val=N) ∧
    (∀x : Fin k,A.1.sample.r a x → x.val ≤ N)

theorem gramSampleFiberMaximum_unique {k : ℕ} (A : GramMinimalConfiguration k)
    (a : Fin k) {N M : ℕ} (hN : GramSampleFiberMaximum A a N)
    (hM : GramSampleFiberMaximum A a M) : N=M := by
  obtain ⟨x,hx,hxN⟩ := hN.1
  obtain ⟨y,hy,hyM⟩ := hM.1
  have hn := hM.2 x hx
  have hm := hN.2 y hy
  omega

theorem gramSampleFiberMaximum_lengthEquiv {k l : ℕ} (h : k=l)
    (A : GramMinimalConfiguration k) (a : Fin k) (N : ℕ) :
    GramSampleFiberMaximum (gramMinimalConfigurationLengthEquiv h A) (Fin.cast h a) N ↔
      GramSampleFiberMaximum A a N := by
  cases h
  rfl

/-- The same original maximum in the positive-length presentation of an
ordered leading insertion. -/
theorem gramOrderedLeadingExtend_singleton_fiber_max {q n : ℕ}
    (hq : 0 < q) (hn : 0 < n) (i : Fin q) (hi : 0 < i.val)
    (P : GramZeroDefectSlice n) (Q : GramMinimalConfiguration q)
    (hs : ∀j,Q.1.sample.r i j → j=i) (a : Fin (q+n)) (ha : a.val=i.val) :
    GramSampleFiberMaximum (gramOrderedLeadingExtend hq hn i P Q) a (i.val+n) := by
  let j : Fin (q+n-n) := Fin.cast (Nat.add_sub_cancel q n).symm i
  let R := gramMinimalConfigurationLengthEquiv (Nat.add_sub_cancel q n).symm Q
  have hsR : ∀x,R.1.sample.r j x → x=j := by
    intro x hx
    have hcast : ∀{r s : ℕ} (h : r=s) (U : GramMinimalConfiguration r)
        (b : Fin r), (∀z,U.1.sample.r b z → z=b) →
        ∀z,(gramMinimalConfigurationLengthEquiv h U).1.sample.r (Fin.cast h b) z →
          z=Fin.cast h b := by
      intro r s h U b hb
      cases h
      exact hb
    exact hcast (Nat.add_sub_cancel q n).symm Q i hs x hx
  have h := gramOrderedLeadingInsert_singleton_fiber_max
    (by omega : 0 < q+n) (by omega : n ≤ q+n) hn
    (by omega : 0 < q+n-n) j hi P R hsR
  have hsA : gramOrderedLeadingStart (by omega : 0 < q+n) (by omega : n ≤ q+n)
      hn (by omega : 0 < q+n-n) j=a := by
    apply Fin.ext
    change (if i.val=0 then q+n-n else i.val)=a.val
    rw [ite_eq_right (by omega : ¬i.val=0)]
    exact ha.symm
  change GramSampleFiberMaximum (gramOrderedLeadingExtend hq hn i P Q)
    (gramOrderedLeadingStart (by omega : 0 < q+n) (by omega : n ≤ q+n)
      hn (by omega : 0 < q+n-n) j) (i.val+n) at h
  rw [hsA] at h
  exact h

/-- M0 keeps the genuine singleton; a positive M word has the exact
maximum of its actual root fiber, with no wrapping in the ordered chart. -/
theorem gramOrderedTreeInsert_singleton_fiber_max {q : ℕ}
    (hq : 0 < q) (i : Fin q) (hi : 0 < i.val)
    (n : ℕ) (P : GramRootedLeadingWord n) (Q : GramMinimalConfiguration q)
    (hs : ∀j,Q.1.sample.r i j → j=i) (a : Fin (q+n)) (ha : a.val=i.val) :
    GramSampleFiberMaximum (gramOrderedTreeInsert hq i n P Q) a (i.val+n) := by
  cases n with
  | zero =>
    have he : a=i := Fin.ext ha
    subst a
    refine ⟨⟨i,Q.1.sample.refl i,by omega⟩,?_⟩
    intro x hx
    rw [hs x hx]
    omega
  | succ n =>
    exact gramOrderedLeadingExtend_singleton_fiber_max hq (by omega) i hi P Q hs a ha

/-- A whole unit's first fresh sample has its last original occurrence
at predecessor + unit length, and that occurrence is present. -/
theorem gramOrderedUnitInsert_fresh_fiber_max {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C : GramCompleteOffcoreUnit n) (Q : GramMinimalConfiguration q)
    (a : Fin (q+n)) (ha : a.val=i.val+1) :
    GramSampleFiberMaximum (gramOrderedUnitInsert hq i n C Q) a (i.val+n) := by
  cases n with
  | zero => exact Empty.elim C
  | succ n =>
    let b := gramOrderedFreshExtendPosition i
    have hs : ∀j,(gramOrderedFreshExtend hq i C.1 Q).1.sample.r b j → j=b := by
      cases q with
      | zero => omega
      | succ q => exact gramOrderedFreshInsert_singleton i C.1 Q
    let a' : Fin ((q+1)+n) := ⟨i.val+1,by have := i.isLt;omega⟩
    have h := gramOrderedTreeInsert_singleton_fiber_max (by omega : 0 < q+1)
      b (by change 0 < i.val+1;omega) n C.2 (gramOrderedFreshExtend hq i C.1 Q)
      hs a' rfl
    have hlen : (q+1)+n=q+(n+1) := by omega
    have he : Fin.cast hlen a'=a := Fin.ext ha.symm
    have hN : b.val+n=i.val+(n+1) := by
      change i.val+1+n=i.val+(n+1)
      omega
    rw [hN] at h
    have ht := (gramSampleFiberMaximum_lengthEquiv hlen _ a' (i.val+(n+1))).mpr h
    rw [he] at ht
    exact ht

/-- Equality of the actual output, allowing different old lengths,
forces equality of the two unit lengths at the same original predecessor. -/
theorem gramOrderedUnitInsert_length_unique {q r n m : ℕ}
    (hq : 0 < q) (hr : 0 < r) (i : Fin q) (j : Fin r)
    (hij : i.val=j.val) (C : GramCompleteOffcoreUnit n) (D : GramCompleteOffcoreUnit m)
    (Q : GramMinimalConfiguration q) (R : GramMinimalConfiguration r)
    (hlen : q+n=r+m)
    (he : gramMinimalConfigurationLengthEquiv hlen (gramOrderedUnitInsert hq i n C Q)=
      gramOrderedUnitInsert hr j m D R) : n=m := by
  have hn : 0 < n := by cases n with | zero => exact Empty.elim C | succ n => omega
  have hm : 0 < m := by cases m with | zero => exact Empty.elim D | succ m => omega
  let a : Fin (q+n) := ⟨i.val+1,by have := i.isLt;omega⟩
  let b : Fin (r+m) := ⟨j.val+1,by have := j.isLt;omega⟩
  have hA := gramOrderedUnitInsert_fresh_fiber_max hq i n C Q a rfl
  have hB := gramOrderedUnitInsert_fresh_fiber_max hr j m D R b rfl
  have hab : Fin.cast hlen a=b := Fin.ext (by exact congrArg (fun x : ℕ => x+1) hij)
  have hA' := (gramSampleFiberMaximum_lengthEquiv hlen _ a (i.val+n)).mpr hA
  rw [he,hab] at hA'
  have hN := gramSampleFiberMaximum_unique _ b hA' hB
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `whole_sample_erasure` -/

section

/-! # An actual whole sample unit has an ordered singleton exterior

A positive complete M interval supplies its own genuine leading word.
The fixed-root ordered erasure of that literal interval has a singleton
at its determined old position, and reattaching the actual M word
reconstructs the original minimum. Singleton status is derived from the
actual clean core bridge, rather than supplied as an inverse premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

section
variable {k : ℕ} (A : GramMinimalConfiguration k) (hk : 0< k) (a : Fin k)
variable (B : GramIntrinsicCleanBlocks A.1)
variable (hBS : (gramIntrinsicDamagedGraph A.1).Adj
  (.inr (.inl B)) (.inl (Quotient.mk A.1.sample a)))
variable (hB : GramIntrinsicBridgeCore A.1 (.inr (.inl B)))
variable (hS : ¬GramIntrinsicBridgeCore A.1 (.inl (Quotient.mk A.1.sample a)))
variable (I : GramWholeOffcoreSampleInterval A.1 hk a (.inl B)) (hn0 : 0< I.length)
variable (i : Fin (k-I.length))
variable (hstart : I.start=(gramOrderedLeadingStart hk (Nat.le_of_lt I.length_lt) hn0 (Nat.sub_pos_of_lt I.length_lt) i))

noncomputable def gramOrderedWholeSampleLeadingWord : GramZeroDefectSlice I.length :=
  ⟨I.minimalConfiguration A.1 A.2.val hk a (.inl B) hBS hB hS hn0,
    I.zero_deficit A.1 A.2.val hk a (.inl B) hBS hB hS hn0⟩

include hstart in
theorem gramOrderedWholeSampleClose : A.1.sample.r (gramChronologicalEdgeAt hk (gramOrderedLeadingStart hk (Nat.le_of_lt I.length_lt) hn0 (Nat.sub_pos_of_lt I.length_lt) i) I.length) (gramOrderedLeadingStart hk (Nat.le_of_lt I.length_lt) hn0 (Nat.sub_pos_of_lt I.length_lt) i) := by
  simpa only [hstart] using I.closes

include hBS hB hS hstart in
theorem gramOrderedWholeSampleMateClosed :
    GramLocalIntervalMateClosed hk (gramOrderedLeadingStart hk (Nat.le_of_lt I.length_lt) hn0 (Nat.sub_pos_of_lt I.length_lt) i) (Nat.le_of_lt I.length_lt) (gramMinimalConfigurationRaw A) := by
  have h := I.mate_closed A.1 A.2.val hk a (.inl B) hBS hB hS
  change GramLocalIntervalMateClosed hk I.start (Nat.le_of_lt I.length_lt)
    (gramMinimalConfigurationRaw A) at h
  simpa only [hstart] using h

noncomputable def gramOrderedWholeSampleExterior : GramMinimalConfiguration (k-I.length) :=
  gramOrderedLeadingErase (k:=k) (n:=I.length) hk (Nat.le_of_lt I.length_lt) hn0 (Nat.sub_pos_of_lt I.length_lt) i A
    (gramOrderedWholeSampleClose A hk a B I hn0 i hstart)
    (gramOrderedWholeSampleMateClosed A hk a B hBS hB hS I hn0 i hstart)

/-- The complete original M word is recovered from the actual local
restriction in the fixed-root chart. -/
theorem gramOrderedWholeSampleLeadingWord_raw :
    gramMinimalConfigurationRaw (gramOrderedWholeSampleLeadingWord A hk a B hBS hB hS I hn0).val=
      (gramOrderedLeadingEraseRaw (k:=k) (n:=I.length) hk (Nat.le_of_lt I.length_lt) hn0 (Nat.sub_pos_of_lt I.length_lt) i (gramMinimalConfigurationRaw A)
        (gramOrderedWholeSampleMateClosed A hk a B hBS hB hS I hn0 i hstart)).1 := by
  change gramLocalClosedRawPairing hk I.start (Nat.le_of_lt I.length_lt) (gramMinimalConfigurationRaw A) _=
    gramLocalClosedRawPairing hk (gramOrderedLeadingStart hk (Nat.le_of_lt I.length_lt) hn0 (Nat.sub_pos_of_lt I.length_lt) i) (Nat.le_of_lt I.length_lt) (gramMinimalConfigurationRaw A) _
  exact gramLocalClosedRawPairing_start_congr hk I.start (gramOrderedLeadingStart hk (Nat.le_of_lt I.length_lt) hn0 (Nat.sub_pos_of_lt I.length_lt) i) (Nat.le_of_lt I.length_lt) (gramMinimalConfigurationRaw A) _ _ hstart

/-- Actual bridge geometry leaves a singleton at precisely the ordered
old position, including all original mate generators. -/
theorem gramOrderedWholeSampleExterior_singleton :
    ∀j,(gramOrderedWholeSampleExterior A hk a B hBS hB hS I hn0 i hstart).1.sample.r i j → j=i := by
  let f := finCycle i
  have hzero : f.symm i=(⟨0,(Nat.sub_pos_of_lt I.length_lt)⟩ : Fin (k-I.length)) := by
    apply f.injective
    rw [Equiv.apply_symm_apply]
    change i=finCycle i ⟨0,(Nat.sub_pos_of_lt I.length_lt)⟩
    apply Fin.ext
    change i.val=(0+i.val) % (k-I.length)
    simp only [Nat.zero_add,Nat.mod_eq_of_lt i.isLt]
  have hm := gramLocalExteriorPairing_minimal (k:=k) (n:=I.length) A.1 A.2.val A.2.property hk I.start (Nat.le_of_lt I.length_lt) hn0 (Nat.sub_pos_of_lt I.length_lt)
    I.closes (I.mate_closed A.1 A.2.val hk a (.inl B) hBS hB hS)
  have hs := congrArg GramWickPattern.sample hm
  change gramSampleSetoid (I.exteriorPairing A.1 A.2.val hk a (.inl B) hBS hB hS).val=
    (gramLocalClosedPattern A.1 hk (gramChronologicalEdgeAt hk I.start I.length)
      (Nat.sub_le k I.length)).sample at hs
  intro j hj
  change (gramLocalClosedPattern A.1 hk (gramChronologicalEdgeAt hk (gramOrderedLeadingStart hk (Nat.le_of_lt I.length_lt) hn0 (Nat.sub_pos_of_lt I.length_lt) i) I.length)
    (Nat.sub_le k I.length)).sample.r (f.symm i) (f.symm j) at hj
  rw [←hstart,←hs,hzero] at hj
  have he := I.exterior_root_singleton A.1 A.2.val hk a B hBS hB hS (f.symm j) hj
  apply f.symm.injective
  exact he.trans hzero.symm

/-- Reinsert the recovered genuine M word at its fixed original chart to
recover the entire actual generated configuration. -/
theorem gramOrderedWholeSample_rebuild :
    gramOrderedLeadingInsert hk (Nat.le_of_lt I.length_lt) hn0 (Nat.sub_pos_of_lt I.length_lt) i
      (gramOrderedWholeSampleLeadingWord A hk a B hBS hB hS I hn0)
      (gramOrderedWholeSampleExterior A hk a B hBS hB hS I hn0 i hstart)=A :=
  gramOrderedLeadingErase_rebuild (k:=k) (n:=I.length) hk (Nat.le_of_lt I.length_lt) hn0 (Nat.sub_pos_of_lt I.length_lt) i A
    (gramOrderedWholeSampleClose A hk a B I hn0 i hstart)
    (gramOrderedWholeSampleMateClosed A hk a B hBS hB hS I hn0 i hstart)
    (gramOrderedWholeSampleLeadingWord A hk a B hBS hB hS I hn0)
    (gramOrderedWholeSampleLeadingWord_raw A hk a B hBS hB hS I hn0 i hstart)

/-- Both genuine local factors reconstruct the actual original unit. The
old predecessor address is forced by the literal ordered position; it is
not an independent choice in the record. -/
theorem gramOrderedWholeSample_unit_record (hi : 0 < i.val) :
    ∃ q : ℕ,∃ hq0 : 0< q,∃ hlen : q+1=k-I.length,∃ j : Fin q,
      j.val+1=i.val ∧ ∃ π : Equiv.Perm (Fin 2),∃ Q : GramMinimalConfiguration q,
        gramOrderedWholeSampleExterior A hk a B hBS hB hS I hn0 i hstart=
          gramMinimalConfigurationLengthEquiv hlen (gramOrderedFreshExtend hq0 j π Q) ∧
        gramOrderedLeadingInsert hk (Nat.le_of_lt I.length_lt) hn0 (Nat.sub_pos_of_lt I.length_lt) i
          (gramOrderedWholeSampleLeadingWord A hk a B hBS hB hS I hn0)
          (gramMinimalConfigurationLengthEquiv hlen (gramOrderedFreshExtend hq0 j π Q))=A := by
  have hK := I.exterior_length_two_le A.1 A.2.val hk a B hBS hB hS A.2.property
  obtain ⟨q,hq0,hlen,j,hj,π,Q,hrec⟩ := exists_gramOrderedFreshExtend_rebuild_any hK
    (gramOrderedWholeSampleExterior A hk a B hBS hB hS I hn0 i hstart) i hi
    (gramOrderedWholeSampleExterior_singleton A hk a B hBS hB hS I hn0 i hstart)
  refine ⟨q,hq0,hlen,j,hj,π,Q,hrec.symm,?_⟩
  rw [hrec]
  exact gramOrderedWholeSample_rebuild A hk a B hBS hB hS I hn0 i hstart

end

/-- M0 is a genuine actual singleton at its aligned original position.
The proof uses the full cyclic exterior; no empty cyclic sample class is
introduced. -/
theorem gramOrderedWholeSample_empty_singleton {k : ℕ}
    (A : GramMinimalConfiguration k) (hk : 0< k) (a : Fin k)
    (B : GramIntrinsicCleanBlocks A.1)
    (hBS : (gramIntrinsicDamagedGraph A.1).Adj
      (.inr (.inl B)) (.inl (Quotient.mk A.1.sample a)))
    (hB : GramIntrinsicBridgeCore A.1 (.inr (.inl B)))
    (hS : ¬GramIntrinsicBridgeCore A.1 (.inl (Quotient.mk A.1.sample a)))
    (I : GramWholeOffcoreSampleInterval A.1 hk a (.inl B))
    (hz : I.length=0) (hstart : I.start=a) :
    ∀j,A.1.sample.r a j → j=a := by
  rcases I with ⟨n,hnlt,b,hedges,hroot,hcl⟩
  change n=0 at hz
  subst n
  change b=a at hstart
  subst b
  let J : GramWholeOffcoreSampleInterval A.1 hk a (.inl B) :=
    ⟨0,hnlt,a,hedges,hroot,hcl⟩
  have hc := J.mate_closed A.1 A.2.val hk a (.inl B) hBS hB hS
  have hm := gramLocalExteriorPairing_minimal_all (k:=k) (n:=0) A.1 A.2.val A.2.property hk a
    (Nat.zero_le k) hk hcl hc
  have hs := congrArg GramWickPattern.sample hm
  change gramSampleSetoid (J.exteriorPairing A.1 A.2.val hk a (.inl B) hBS hB hS).val=
    (gramLocalClosedPattern A.1 hk (gramChronologicalEdgeAt hk a 0) (Nat.sub_le k 0)).sample at hs
  intro j hj
  let u := (gramChronologicalIndexEquiv hk a).symm j
  have hu : gramChronologicalEdgeAt hk a u.val=j :=
    (gramChronologicalIndexEquiv hk a).apply_symm_apply j
  have hr : (gramSampleSetoid (J.exteriorPairing A.1 A.2.val hk a (.inl B) hBS hB hS).val).r
      (⟨0,hk⟩ : Fin k) u := by
    rw [hs]
    change A.1.sample.r
      (gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a 0) 0)
      (gramChronologicalEdgeAt hk (gramChronologicalEdgeAt hk a 0) u.val)
    simpa only [gramChronologicalEdgeAt_zero,hu] using hj
  have he := J.exterior_root_singleton A.1 A.2.val hk a B hBS hB hS u hr
  rw [he] at hu
  exact hu.symm.trans (gramChronologicalEdgeAt_zero hk a)

/-- An actual empty leading decoration gives the same exact ordered fresh
unit record directly, rather than passing through an empty sample kernel. -/
theorem gramOrderedWholeSample_empty_unit_record {k : ℕ}
    (A : GramMinimalConfiguration k) (hk : 0< k) (a : Fin k) (ha : 0< a.val)
    (B : GramIntrinsicCleanBlocks A.1)
    (hBS : (gramIntrinsicDamagedGraph A.1).Adj
      (.inr (.inl B)) (.inl (Quotient.mk A.1.sample a)))
    (hB : GramIntrinsicBridgeCore A.1 (.inr (.inl B)))
    (hS : ¬GramIntrinsicBridgeCore A.1 (.inl (Quotient.mk A.1.sample a)))
    (I : GramWholeOffcoreSampleInterval A.1 hk a (.inl B))
    (hz : I.length=0) (hstart : I.start=a) :
    ∃ q : ℕ,∃ hq0 : 0< q,∃ hlen : q+1=k,∃ j : Fin q,
      j.val+1=a.val ∧ ∃ π : Equiv.Perm (Fin 2),∃ Q : GramMinimalConfiguration q,
        gramMinimalConfigurationLengthEquiv hlen (gramOrderedFreshExtend hq0 j π Q)=A := by
  have hK : 2≤ k := by
    have h := I.exterior_length_two_le A.1 A.2.val hk a B hBS hB hS A.2.property
    simpa only [hz,Nat.sub_zero] using h
  exact exists_gramOrderedFreshExtend_rebuild_any hK A a ha
    (gramOrderedWholeSample_empty_singleton A hk a B hBS hB hS I hz hstart)

end EllipsoidFitting.Graph.CompressedLiftGram

end
