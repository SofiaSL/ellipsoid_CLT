import graph.offdiag.gram.ordered.decoration_pure
import graph.offdiag.gram.independent.cycle_decoder
import graph.offdiag.gram.ordered.dirty_singleton_family

/-!
# Gap array source values

This module collects the following parts, each in its own section:

- `decoded_cycle_pure_root`: The concrete code decoder lands in the genuine rooted pure-core slice
- `gap_array_source_values`: The actual ordered source map of an independent gap array
-/

/-! ## `decoded_cycle_pure_root` -/

section

/-! # The concrete code decoder lands in the genuine rooted pure-core slice

Every bare source is actual core, including original root zero. The
canonical full gap decoder preserves the empty actual attachment set and
exact source count 2ell. This establishes membership in the original
rooted family; its full inverse and exact family equality are separate.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramBareCycleConfiguration_pure_root (ell : ℕ) (hell : 2≤ ell)
    (π : Fin ell → Equiv.Perm (Fin 2)) :
    GramPureRootedSourceSlice ell (gramBareCycleConfigurationOfOrientation ell hell π).val := by
  let B := gramBareCycleConfigurationOfOrientation ell hell π
  constructor
  · exact ⟨B.property.2,gramBareCycle_coreSourcePorts_card ell B⟩
  · refine ⟨⟨0,by omega⟩,rfl,?_⟩
    rw [gramIntrinsicCoreSourcePorts_eq_univ B.val.1 B.property.1]
    exact Finset.mem_univ _

 theorem gramIndependentCycleDecode_pure_root (ell n : ℕ) (hell : 2≤ ell)
    (C : GramIndependentDecoratedCycle ell n) :
    GramPureRootedSourceSlice ell (gramIndependentCycleDecode ell n hell C) := by
  unfold gramIndependentCycleDecode
  apply gramOrderedGapArrayInsert_pure_root
  apply gramPureRootedSourceSlice_lengthEquiv
  exact gramBareCycleConfiguration_pure_root ell hell C.1

 theorem gramIndependentCycleDecode_rooted_original_slice (ell n : ℕ) (hell : 2≤ ell)
    (C : GramIndependentDecoratedCycle ell n) :
    GramPureCoreSourceSlice ell (gramIndependentCycleDecode ell n hell C).1 ∧
      (⟨0,by omega⟩ : Fin (2*ell+n))∈
        gramIntrinsicCoreSourcePorts (gramIndependentCycleDecode ell n hell C).1 := by
  obtain ⟨hP,r,hr0,hr⟩ := gramIndependentCycleDecode_pure_root ell n hell C
  refine ⟨hP,?_⟩
  have he : r=(⟨0,by omega⟩ : Fin (2*ell+n)) := Fin.ext hr0
  exact he ▸ hr

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `gap_array_source_values` -/

section

/-! # The actual ordered source map of an independent gap array

Only the literal decoration lengths enter this map. It is strictly
increasing, fixes the old prefix before any decorated gap, and translates
the old suffix by the total inserted length. The last original source
recovers the final gap length even when that gap wraps past root zero.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 def gramOrderedGapArraySourceMap : (r n : ℕ) → GramIndependentGapArray r n → ℕ → ℕ
  | 0,_,_,x => x
  | r+1,n,C,x => gramOrderedGapArraySourceMap r (n-C.1.val) C.2.2
      (gramSourceAfterShift r C.1.val x)

 theorem gramSourceAfterShift_strictMono (i n : ℕ) : StrictMono (gramSourceAfterShift i n) := by
  intro x y hxy
  dsimp [gramSourceAfterShift]
  split_ifs <;> omega

 theorem gramOrderedGapArraySourceMap_strictMono (r n : ℕ) (C : GramIndependentGapArray r n) :
    StrictMono (gramOrderedGapArraySourceMap r n C) := by
  induction r generalizing n with
  | zero => exact strictMono_id
  | succ r ih => exact (ih (n-C.1.val) C.2.2).comp (gramSourceAfterShift_strictMono r C.1.val)

 theorem gramOrderedGapArraySourceMap_above (r n : ℕ) (C : GramIndependentGapArray r n)
    (x : ℕ) (hx : r≤ x) : gramOrderedGapArraySourceMap r n C x=x+n := by
  induction r generalizing n x with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact Empty.elim C
  | succ r ih =>
    rw [gramOrderedGapArraySourceMap,gramSourceAfterShift,
      ite_eq_right (show ¬x≤ r by omega),ih (n-C.1.val) C.2.2 (x+C.1.val) (by omega)]
    have hc:=C.1.isLt
    omega

 theorem gramOrderedGapArraySourceMap_last (r n : ℕ) (C : GramIndependentGapArray (r+1) n) :
    gramOrderedGapArraySourceMap (r+1) n C r=r+(n-C.1.val) := by
  rw [gramOrderedGapArraySourceMap,gramSourceAfterShift,ite_eq_left le_rfl,
    gramOrderedGapArraySourceMap_above r (n-C.1.val) C.2.2 r le_rfl]

 theorem gramOrderedGapArrayInsert_sourceValues (r n : ℕ) {q : ℕ} (hq : 0< q)
    (hr : r≤ q) (C : GramIndependentGapArray r n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    gramIntrinsicCoreSourceValues (gramOrderedGapArrayInsert r n hq hr C Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramOrderedGapArraySourceMap r n C) := by
  induction r generalizing n q with
  | zero =>
    cases n with
    | zero => simp [gramOrderedGapArrayInsert,gramOrderedGapArraySourceMap]
    | succ n => exact Empty.elim C
  | succ r ih =>
    rw [gramOrderedGapArrayInsert,gramMinimalConfigurationLengthEquiv_sourceValues,
      ih _ _ _ _ _ (gramOrderedGapInsert_pure_root hq ⟨r,by omega⟩ _ _ Q ell hQ),
      gramOrderedGapInsert_sourceValues hq ⟨r,by omega⟩ _ _ Q ell hQ,
      Finset.image_image]
    rfl

 theorem gramOrderedGapArraySourceMap_zero (r n : ℕ) (C : GramIndependentGapArray r n) :
    gramOrderedGapArraySourceMap r n C 0=0 := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    rw [gramOrderedGapArraySourceMap,gramSourceAfterShift,ite_eq_left (Nat.zero_le r)]
    exact ih _ _

 def gramOrderedGapArraySourceEmbedding {q : ℕ} (r n : ℕ) (hr : r≤ q)
    (C : GramIndependentGapArray r n) : Fin q ↪ Fin (q+n) where
  toFun j := ⟨gramOrderedGapArraySourceMap r n C j.val,by
    by_cases hj : r≤ j.val
    · rw [gramOrderedGapArraySourceMap_above r n C j.val hj]
      have hb:=j.isLt;omega
    · have hb := gramOrderedGapArraySourceMap_strictMono r n C (show j.val< r by omega)
      rw [gramOrderedGapArraySourceMap_above r n C r le_rfl] at hb
      omega⟩
  inj' := by
    intro x y h
    apply Fin.ext
    exact (gramOrderedGapArraySourceMap_strictMono r n C).injective (congrArg Fin.val h)

 theorem gramOrderedGapArraySourceEmbedding_strictMono {q : ℕ} (r n : ℕ) (hr : r≤ q)
    (C : GramIndependentGapArray r n) : StrictMono (gramOrderedGapArraySourceEmbedding r n hr C) := by
  intro x y hxy
  exact gramOrderedGapArraySourceMap_strictMono r n C hxy

 theorem gramOrderedGapArrayInsert_source_image (r n : ℕ) {q : ℕ} (hq : 0< q)
    (hr : r≤ q) (C : GramIndependentGapArray r n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    gramIntrinsicCoreSourcePorts (gramOrderedGapArrayInsert r n hq hr C Q).1 =
      (gramIntrinsicCoreSourcePorts Q.1).image (gramOrderedGapArraySourceEmbedding r n hr C) := by
  have hs:=gramOrderedGapArrayInsert_sourceValues r n hq hr C Q ell hQ
  ext y
  constructor
  · intro hy
    have hv : y.val∈gramIntrinsicCoreSourceValues
        (gramOrderedGapArrayInsert r n hq hr C Q).1 := Finset.mem_image.mpr ⟨y,hy,rfl⟩
    rw [hs] at hv
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hv
    obtain ⟨j,hj,hjv⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr ⟨j,hj,?_⟩
    apply Fin.ext
    change gramOrderedGapArraySourceMap r n C j.val=y.val
    rwa [hjv]
  · intro hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    have hv : (gramOrderedGapArraySourceEmbedding r n hr C j).val∈
        gramIntrinsicCoreSourceValues (gramOrderedGapArrayInsert r n hq hr C Q).1 := by
      rw [hs]
      exact Finset.mem_image.mpr ⟨j.val,Finset.mem_image.mpr ⟨j,hj,rfl⟩,rfl⟩
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hv
    exact (Fin.ext he) ▸ hx

 theorem gramOrderedGapArrayInsert_last_source (r n : ℕ)
    (C : GramIndependentGapArray (r+1) n) (Q : GramMinimalConfiguration (r+1))
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q)
    (hlast : Fin.last r∈gramIntrinsicCoreSourcePorts Q.1) :
    r+(n-C.1.val)∈gramIntrinsicCoreSourceValues
      (gramOrderedGapArrayInsert (r+1) n (by omega) le_rfl C Q).1 ∧
    ∀ x∈gramIntrinsicCoreSourceValues
      (gramOrderedGapArrayInsert (r+1) n (by omega) le_rfl C Q).1,x≤ r+(n-C.1.val) := by
  rw [gramOrderedGapArrayInsert_sourceValues _ _ _ _ _ Q ell hQ]
  constructor
  · refine Finset.mem_image.mpr ⟨r,?_,gramOrderedGapArraySourceMap_last r n C⟩
    exact Finset.mem_image.mpr ⟨Fin.last r,hlast,rfl⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    have hj : j.val≤ r := by have hj:=j.isLt;omega
    simpa only [gramOrderedGapArraySourceMap_last] using
      (gramOrderedGapArraySourceMap_strictMono (r+1) n C).monotone hj

 theorem gramOrderedGapArrayInsert_equal_head_length (r n : ℕ)
    (C D : GramIndependentGapArray (r+1) n) (Q R : GramMinimalConfiguration (r+1))
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) (hR : GramPureRootedSourceSlice ell R)
    (hQlast : Fin.last r∈gramIntrinsicCoreSourcePorts Q.1)
    (hRlast : Fin.last r∈gramIntrinsicCoreSourcePorts R.1)
    (h : gramOrderedGapArrayInsert (r+1) n (by omega) le_rfl C Q=
      gramOrderedGapArrayInsert (r+1) n (by omega) le_rfl D R) : C.1.val=D.1.val := by
  have hC:=gramOrderedGapArrayInsert_last_source r n C Q ell hQ hQlast
  have hD:=gramOrderedGapArrayInsert_last_source r n D R ell hR hRlast
  have hs:=congrArg (fun A : GramMinimalConfiguration ((r+1)+n) =>
    gramIntrinsicCoreSourceValues A.1) h
  rw [hs] at hC
  have hCD:=hD.2 _ hC.1
  have hDC:=hC.2 _ hD.1
  have hc:=C.1.isLt
  have hd:=D.1.isLt
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
