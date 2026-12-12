import graph.offdiag.gram.gap_array_source_values
import graph.offdiag.gram.pure.source_prefix
import graph.offdiag.gram.ordered.decoration_covered_transport

/-!
# Decoration retained coverage

This module collects the following parts, each in its own section:

- `ascending_gap_decoder`: Ascending reconstruction of the same independent gap records
- `decoration_retained_coverage`: Every retained original edge reflects its actual clean/dirty kind
-/

/-! ## `ascending_gap_decoder` -/

section

/-! # Ascending reconstruction of the same independent gap records

Lower original gaps are reconstructed first. The next gap is therefore
inserted at its literal retained position r plus the already inserted
length. This constructor is suited to an inverse that erases the highest
remaining source gap. It is an actual original minimum, with the exact
independent weight and the original sorted source map.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 noncomputable def gramAscendingGapArrayInsert : (r n : ℕ) →
    {q : ℕ} → (hq : 0< q) → r≤ q → GramIndependentGapArray r n →
      GramMinimalConfiguration q → GramMinimalConfiguration (q+n)
  | 0,0,_,_,_,_,Q => Q
  | 0,n+1,_,_,_,C,_ => nomatch C
  | r+1,n,q,hq,hr,C,Q =>
    let R := gramAscendingGapArrayInsert r (n-C.1.val) hq (by omega) C.2.2 Q
    gramMinimalConfigurationLengthEquiv (by have hc:=C.1.isLt;omega :
      (q+(n-C.1.val))+C.1.val=q+n)
      (gramOrderedGapInsert (by omega) ⟨r+(n-C.1.val),by omega⟩ C.1.val C.2.1 R)

 theorem gramAscendingGapArrayInsert_weight (r n : ℕ) {q : ℕ} (hq : 0< q)
    (hr : r≤ q) (C : GramIndependentGapArray r n) (Q : GramMinimalConfiguration q) (d m : ℕ) :
    gramMinimalColorWeight (gramAscendingGapArrayInsert r n hq hr C Q) d m =
      gramIndependentGapArrayWeight d m r n C*gramMinimalColorWeight Q d m := by
  induction r generalizing n q with
  | zero =>
    cases n with
    | zero => simp only [gramAscendingGapArrayInsert,gramIndependentGapArrayWeight,one_mul]
    | succ n => exact Empty.elim C
  | succ r ih =>
    rw [gramAscendingGapArrayInsert,gramMinimalConfigurationLengthEquiv_weight,
      gramOrderedGapInsert_weight,ih]
    change _=(gramIndependentGapDecorationWeight C.1.val d m C.2.1*
      gramIndependentGapArrayWeight d m r (n-C.1.val) C.2.2)*gramMinimalColorWeight Q d m
    ring

 theorem gramAscendingGapArrayInsert_deficit (r n : ℕ) {q : ℕ} (hq : 0< q)
    (hr : r≤ q) (C : GramIndependentGapArray r n) (Q : GramMinimalConfiguration q) :
    gramDimensionDeficit (gramAscendingGapArrayInsert r n hq hr C Q).1=gramDimensionDeficit Q.1 := by
  induction r generalizing n q with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact Empty.elim C
  | succ r ih =>
    rw [gramAscendingGapArrayInsert,gramMinimalConfigurationLengthEquiv_deficit,
      gramOrderedGapInsert_deficit,ih]

 theorem gramAscendingGapArrayInsert_pure_root (r n : ℕ) {q : ℕ} (hq : 0< q)
    (hr : r≤ q) (C : GramIndependentGapArray r n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    GramPureRootedSourceSlice ell (gramAscendingGapArrayInsert r n hq hr C Q) := by
  induction r generalizing n q with
  | zero =>
    cases n with
    | zero => exact hQ
    | succ n => exact Empty.elim C
  | succ r ih =>
    rw [gramAscendingGapArrayInsert]
    apply gramPureRootedSourceSlice_lengthEquiv
    apply gramOrderedGapInsert_pure_root
    exact ih _ _ _ _ Q hQ

 theorem gramOrderedGapArraySourceMap_shift (r t h : ℕ) (C : GramIndependentGapArray r t)
    (x : ℕ) :
    gramSourceAfterShift (r+t) h (gramOrderedGapArraySourceMap r t C x)=
      gramOrderedGapArraySourceMap r t C (gramSourceAfterShift r h x) := by
  by_cases hx : x≤ r
  · have hb := (gramOrderedGapArraySourceMap_strictMono r t C).monotone hx
    rw [gramOrderedGapArraySourceMap_above r t C r le_rfl] at hb
    rw [gramSourceAfterShift,ite_eq_left hb,gramSourceAfterShift,ite_eq_left hx]
  · rw [gramOrderedGapArraySourceMap_above r t C x (by omega),gramSourceAfterShift,
      ite_eq_right (show ¬x+t≤ r+t by omega),gramSourceAfterShift,ite_eq_right hx,
      gramOrderedGapArraySourceMap_above r t C (x+h) (by omega)]
    omega

 theorem gramAscendingGapArrayInsert_sourceValues (r n : ℕ) {q : ℕ} (hq : 0< q)
    (hr : r≤ q) (C : GramIndependentGapArray r n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    gramIntrinsicCoreSourceValues (gramAscendingGapArrayInsert r n hq hr C Q).1 =
      (gramIntrinsicCoreSourceValues Q.1).image (gramOrderedGapArraySourceMap r n C) := by
  induction r generalizing n q with
  | zero =>
    cases n with
    | zero => simp [gramAscendingGapArrayInsert,gramOrderedGapArraySourceMap]
    | succ n => exact Empty.elim C
  | succ r ih =>
    rw [gramAscendingGapArrayInsert,gramMinimalConfigurationLengthEquiv_sourceValues,
      gramOrderedGapInsert_sourceValues _ _ _ _ _ ell
        (gramAscendingGapArrayInsert_pure_root r _ hq (by omega) C.2.2 Q ell hQ),
      ih _ _ _ _ Q hQ,Finset.image_image]
    apply Finset.image_congr
    intro x _
    exact gramOrderedGapArraySourceMap_shift r (n-C.1.val) C.1.val C.2.2 x

 theorem gramAscendingGapArrayInsert_source_image (r n : ℕ) {q : ℕ} (hq : 0< q)
    (hr : r≤ q) (C : GramIndependentGapArray r n) (Q : GramMinimalConfiguration q)
    (ell : ℕ) (hQ : GramPureRootedSourceSlice ell Q) :
    gramIntrinsicCoreSourcePorts (gramAscendingGapArrayInsert r n hq hr C Q).1 =
      (gramIntrinsicCoreSourcePorts Q.1).image (gramOrderedGapArraySourceEmbedding r n hr C) := by
  have hv : gramIntrinsicCoreSourceValues (gramAscendingGapArrayInsert r n hq hr C Q).1 =
      gramIntrinsicCoreSourceValues (gramOrderedGapArrayInsert r n hq hr C Q).1 :=
    (gramAscendingGapArrayInsert_sourceValues r n hq hr C Q ell hQ).trans
      (gramOrderedGapArrayInsert_sourceValues r n hq hr C Q ell hQ).symm
  have hp := Finset.image_injective (Fin.val_injective : Function.Injective (@Fin.val (q+n))) hv
  rw [hp,gramOrderedGapArrayInsert_source_image r n hq hr C Q ell hQ]

 theorem gramAscendingGapArrayInsert_source_prefix (ell r n : ℕ) (hell : 0< ell)
    (hr : r≤2*ell) (C : GramIndependentGapArray r n) (Q : GramMinimalConfiguration (2*ell))
    (hQ : GramPureRootedSourceSlice ell Q) (hS : gramIntrinsicCoreSourcePorts Q.1=Finset.univ) :
    GramPureSourcePrefix ell r n (gramAscendingGapArrayInsert r n (by omega) hr C Q) := by
  let A := gramAscendingGapArrayInsert r n (by omega : 0<2*ell) hr C Q
  have hA : GramPureRootedSourceSlice ell A :=
    gramAscendingGapArrayInsert_pure_root r n (by omega) hr C Q ell hQ
  have hs : gramIntrinsicCoreSourcePorts A.1=
      Finset.univ.image (gramOrderedGapArraySourceEmbedding r n hr C) := by
    rw [gramAscendingGapArrayInsert_source_image r n (by omega) hr C Q ell hQ,hS]
  have hf : (fun j=>gramOrderedGapArraySourceEmbedding r n hr C j)=
      gramPureSourceOrderEmbedding A hA := by
    apply Finset.orderEmbOfFin_unique hA.1.2
    · intro j
      rw [hs]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    · exact gramOrderedGapArraySourceEmbedding_strictMono r n hr C
  refine ⟨hA,?_⟩
  intro j hj
  rw [←hf]
  exact gramOrderedGapArraySourceMap_above r n C j.val hj

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `decoration_retained_coverage` -/

section

/-! # Every retained original edge reflects its actual clean/dirty kind

The unconditional statement is pointwise on the true chronological old
edge embedding. Thus a fixed actual terminal source mask determines every
later source kind, even before admissible source-set transport is used.
No attachment-free or supplied core-stability condition occurs.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 def gramGapRetainedEdge {q : ℕ} (i : Fin q) (n : ℕ) (j : Fin q) : Fin (q+n) :=
  ⟨gramSourceAfterShift i.val n j.val,by
    have hj:=j.isLt
    dsimp [gramSourceAfterShift]
    split_ifs <;> omega⟩

 theorem gramOrderedTreeRetainedEdge_next {q : ℕ} (hq : 0 < q) (i : Fin q) (n : ℕ) (j : Fin q) :
    gramOrderedTreeRetainedEdge hq (nextIndex i) n j=gramGapRetainedEdge i n j := by
  apply Fin.ext
  rw [gramOrderedTreeRetainedEdge_val]
  change gramSourceBeforeShift (nextIndex i).val n j.val=gramSourceAfterShift i.val n j.val
  have hi:=i.isLt
  have hj:=j.isLt
  have hnext : (nextIndex i).val=if i.val+1 < q then i.val+1 else 0:=by
    change (i.val+1)%q=if i.val+1 < q then i.val+1 else 0
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have he : i.val+1=q:=by omega
      rw [he,Nat.mod_self]
  rw [hnext]
  by_cases ht : i.val+1 < q
  · rw [ite_eq_left ht]
    dsimp [gramSourceBeforeShift,gramSourceAfterShift]
    split_ifs <;> omega
  · rw [ite_eq_right ht]
    simp [gramSourceBeforeShift,gramSourceAfterShift,show j.val ≤ i.val by omega]

 theorem gramOrderedFreshExtend_covered_retained {q : ℕ} (hq : 0 < q) (i : Fin q)
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration q) (j : Fin q) :
    gramGapRetainedEdge i 1 j∈gramIntrinsicCoveredEdges (gramOrderedFreshExtend hq i π Q).1 ↔
      j∈gramIntrinsicCoveredEdges Q.1 := by
  cases q with
  | zero => omega
  | succ q =>
    have he : gramGapRetainedEdge i 1 j=gramOrderedFreshRetainedEdge i j:=by
      apply Fin.ext
      rw [gramOrderedFreshRetainedEdge_val]
      rfl
    rw [he]
    exact gramOrderedFreshInsert_covered_retained i π Q j

 theorem gramOrderedUnitInsert_covered_retained {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C : GramCompleteOffcoreUnit n) (Q : GramMinimalConfiguration q) (j : Fin q) :
    gramGapRetainedEdge i n j∈gramIntrinsicCoveredEdges (gramOrderedUnitInsert hq i n C Q).1 ↔
      j∈gramIntrinsicCoveredEdges Q.1 := by
  cases n with
  | zero => exact Empty.elim C
  | succ n =>
    let F:=gramOrderedFreshExtend hq i C.1 Q
    let a : Fin (q+1):=⟨i.val+1,by have hi:=i.isLt;omega⟩
    let b:=gramGapRetainedEdge i 1 j
    let e:=gramOrderedTreeRetainedEdge (by omega : 0 < q+1) a n b
    have ht:=gramOrderedTreeInsert_covered_retained (by omega : 0 < q+1) a n C.2 F b
    have hf:=gramOrderedFreshExtend_covered_retained hq i C.1 Q j
    have hv : (gramGapRetainedEdge i (n+1) j).val=e.val:=by
      change gramSourceAfterShift i.val (n+1) j.val=(gramOrderedTreeRetainedEdge _ a n b).val
      rw [gramOrderedTreeRetainedEdge_val]
      change gramSourceAfterShift i.val (n+1) j.val=
        gramSourceBeforeShift (i.val+1) n (gramSourceAfterShift i.val 1 j.val)
      dsimp [gramSourceBeforeShift,gramSourceAfterShift]
      split_ifs <;> omega
    rw [gramOrderedUnitInsert]
    exact (decorationCovered_cast (by omega : (q+1)+n=q+(n+1))
      (gramOrderedTreeInsert (by omega : 0 < q+1) a n C.2 F) e
      (gramGapRetainedEdge i (n+1) j) hv).trans (ht.trans hf)

 theorem gramOrderedUnitListInsert_covered_retained (n : ℕ) {q : ℕ} (hq : 0 < q)
    (i : Fin q) (C : GramOrderedOffcoreUnitList n) (Q : GramMinimalConfiguration q) (j : Fin q) :
    gramGapRetainedEdge i n j∈gramIntrinsicCoveredEdges (gramOrderedUnitListInsert n hq i C Q).1 ↔
      j∈gramIntrinsicCoveredEdges Q.1 := by
  induction n using Nat.strong_induction_on with
  | ind N ih =>
    cases N with
    | zero =>
      have he : gramGapRetainedEdge i 0 j=j:=by
        apply Fin.ext
        dsimp [gramGapRetainedEdge,gramSourceAfterShift]
        split_ifs <;> omega
      rw [gramOrderedUnitListInsert,he]
    | succ n =>
      let U:=gramOrderedUnitListSuccEquiv n C
      let t:=n-U.1.val
      let R:=gramOrderedUnitListInsert t hq i U.2.2 Q
      let a : Fin (q+t):=Fin.castLE (by omega) i
      let b:=gramGapRetainedEdge i t j
      let e:=gramGapRetainedEdge a (U.1.val+1) b
      have hu:=gramOrderedUnitInsert_covered_retained (by omega : 0 < q+t) a
        (U.1.val+1) U.2.1 R b
      have ht:=ih t (by dsimp [t];omega) U.2.2
      have hv : (gramGapRetainedEdge i (n+1) j).val=e.val:=by
        change gramSourceAfterShift i.val (n+1) j.val=
          gramSourceAfterShift i.val (U.1.val+1) (gramSourceAfterShift i.val t j.val)
        have hU:=U.1.isLt
        dsimp [gramSourceAfterShift,t]
        split_ifs <;> omega
      rw [gramOrderedUnitListInsert]
      exact (decorationCovered_cast (by have hU:=U.1.isLt;dsimp [t];omega :
          (q+t)+(U.1.val+1)=q+(n+1))
        (gramOrderedUnitInsert (by omega : 0 < q+t) a (U.1.val+1) U.2.1 R) e
        (gramGapRetainedEdge i (n+1) j) hv).trans (hu.trans ht)

 theorem gramOrderedGapInsert_covered_retained {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q) (j : Fin q) :
    gramGapRetainedEdge i n j∈gramIntrinsicCoveredEdges (gramOrderedGapInsert hq i n C Q).1 ↔
      j∈gramIntrinsicCoveredEdges Q.1 := by
  let t:=n-C.1.val
  let R:=gramOrderedTreeInsert hq (nextIndex i) t C.2.2 Q
  let a : Fin (q+t):=Fin.castLE (by omega) i
  let b:=gramGapRetainedEdge i t j
  let e:=gramGapRetainedEdge a C.1.val b
  have hl:=gramOrderedUnitListInsert_covered_retained C.1.val (by omega : 0 < q+t) a C.2.1 R b
  have ht:=gramOrderedTreeInsert_covered_retained hq (nextIndex i) t C.2.2 Q j
  rw [gramOrderedTreeRetainedEdge_next] at ht
  have hv : (gramGapRetainedEdge i n j).val=e.val:=by
    change gramSourceAfterShift i.val n j.val=
      gramSourceAfterShift i.val C.1.val (gramSourceAfterShift i.val t j.val)
    have hC:=C.1.isLt
    dsimp [gramSourceAfterShift,t]
    split_ifs <;> omega
  unfold gramOrderedGapInsert
  exact (decorationCovered_cast (by have hC:=C.1.isLt;dsimp [t];omega : (q+t)+C.1.val=q+n)
    (gramOrderedUnitListInsert C.1.val (by omega : 0 < q+t) a C.2.1 R) e
    (gramGapRetainedEdge i n j) hv).trans (hl.trans ht)

 theorem gramAscendingGapArrayInsert_covered_retained (r n : ℕ) {q : ℕ} (hq : 0 < q)
    (hr : r≤ q) (C : GramIndependentGapArray r n) (Q : GramMinimalConfiguration q) (j : Fin q) :
    gramOrderedGapArraySourceEmbedding r n hr C j∈gramIntrinsicCoveredEdges
      (gramAscendingGapArrayInsert r n hq hr C Q).1 ↔ j∈gramIntrinsicCoveredEdges Q.1 := by
  induction r generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ n => exact Empty.elim C
  | succ r ih =>
    let t:=n-C.1.val
    let R:=gramAscendingGapArrayInsert r t hq (by omega) C.2.2 Q
    let a : Fin (q+t):=⟨r+t,by omega⟩
    let b:=gramOrderedGapArraySourceEmbedding r t (by omega) C.2.2 j
    let e:=gramGapRetainedEdge a C.1.val b
    have hg:=gramOrderedGapInsert_covered_retained (by omega : 0 < q+t) a C.1.val C.2.1 R b
    have ht:=ih t (by omega) C.2.2
    have hv : (gramOrderedGapArraySourceEmbedding (r+1) n hr C j).val=e.val:=by
      change gramOrderedGapArraySourceMap (r+1) n C j.val=
        gramSourceAfterShift (r+t) C.1.val (gramOrderedGapArraySourceMap r t C.2.2 j.val)
      rw [gramOrderedGapArraySourceMap_shift]
      rfl
    rw [gramAscendingGapArrayInsert]
    exact (decorationCovered_cast (by have hC:=C.1.isLt;dsimp [t];omega : (q+t)+C.1.val=q+n)
      (gramOrderedGapInsert (by omega : 0 < q+t) a C.1.val C.2.1 R) e
      (gramOrderedGapArraySourceEmbedding (r+1) n hr C j) hv).trans (hg.trans ht)

end EllipsoidFitting.Graph.CompressedLiftGram

end
