import graph.offdiag.gram.decoration_retained_coverage
import graph.offdiag.gram.restricted.gap
import graph.offdiag.gram.ordered.gap_injective
import graph.offdiag.gram.rooted.source_prefix

/-!
# Ascending rank

This module collects the following parts, each in its own section:

- `gap_source_transport`: Actual source transport for a fixed terminal-kind decoration family
- `ascending_decoder`: The actual fixed terminal mask controls the original decoder
- `ascending_rank`: Actual source ranks recover restricted ascending head lengths
-/

/-! ## `gap_source_transport` -/

section

/-! # Actual source transport for a fixed terminal-kind decoration family

A zero unit list is always admissible, including at a genuine dirty source.
Every positive list is allowed only at an actual covered source. Original
retained-edge coverage propagates the terminal's computed fixed mask
through the whole ascending decoder. Source sets are then proved from
actual graph maps, without an empty-attachment premise.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramOrderedGapInsert_sourceValues_of_admissible {q : ℕ} (hq : 0 < q) (i : Fin q)
    (n : ℕ) (C : GramIndependentGapDecoration n) (Q : GramMinimalConfiguration q)
    (hC : C.1.val=0 ∨ i∈gramIntrinsicCoveredEdges Q.1) :
    gramIntrinsicCoreSourceValues (gramOrderedGapInsert hq i n C Q).1=
      (gramIntrinsicCoreSourceValues Q.1).image (gramSourceAfterShift i.val n) := by
  rcases hC with hz|hc
  · obtain ⟨P,rfl⟩:=exists_gramGapCornerRecord C hz
    rw [gramOrderedGapInsert_corner]
    exact gramOrderedTreeInsert_next_sourceValues hq i n P Q
  · exact gramOrderedGapInsert_sourceValues_of_covered hq i n C Q hc

 theorem gramRestrictedGapEmbed_admissible {q : ℕ} (_hq : 0 < q) (i : Fin q)
    (Q : GramMinimalConfiguration q) (clean : Bool)
    (hclean : clean=true ↔ i∈gramIntrinsicCoveredEdges Q.1)
    (n : ℕ) (C : GramRestrictedGapDecoration clean n) :
    (gramRestrictedGapEmbed clean n C).1.val=0 ∨ i∈gramIntrinsicCoveredEdges Q.1 := by
  have hi:=(gramRestrictedGapEmbed_image clean n (gramRestrictedGapEmbed clean n C)).mp ⟨C,rfl⟩
  rcases hi with hc|hz
  · exact Or.inr (hclean.mp hc)
  · exact Or.inl hz

 theorem gramAscendingRestrictedGapArrayInsert_sourceValues (r n : ℕ) {q : ℕ} (hq : 0 < q)
    (hr : r ≤ q) (mask : Fin r → Bool) (C : GramRestrictedGapArray r n mask)
    (Q : GramMinimalConfiguration q)
    (hmask : ∀j : Fin r,mask j=true ↔ Fin.castLE hr j∈gramIntrinsicCoveredEdges Q.1) :
    gramIntrinsicCoreSourceValues
        (gramAscendingGapArrayInsert r n hq hr (gramRestrictedGapArrayEmbed r n mask C) Q).1=
      (gramIntrinsicCoreSourceValues Q.1).image
        (gramOrderedGapArraySourceMap r n (gramRestrictedGapArrayEmbed r n mask C)) := by
  induction r generalizing n with
  | zero => cases n with
    | zero => simp [gramAscendingGapArrayInsert,gramOrderedGapArraySourceMap]
    | succ n => exact Empty.elim C
  | succ r ih =>
    let t:=n-C.1.val
    let T:=gramRestrictedGapArrayEmbed r t (fun j=>mask j.castSucc) C.2.2
    let R:=gramAscendingGapArrayInsert r t hq (by omega) T Q
    let a : Fin (q+t):=⟨r+t,by omega⟩
    let j : Fin q:=⟨r,by omega⟩
    have hcov : a∈gramIntrinsicCoveredEdges R.1 ↔ j∈gramIntrinsicCoveredEdges Q.1:=by
      have hh:=gramAscendingGapArrayInsert_covered_retained r t hq (by omega) T Q j
      have he : gramOrderedGapArraySourceEmbedding r t (by omega) T j=a:=by
        apply Fin.ext
        exact gramOrderedGapArraySourceMap_above r t T r le_rfl
      rw [he] at hh
      exact hh
    have hadmiss : (gramRestrictedGapEmbed (mask (Fin.last r)) C.1.val C.2.1).1.val=0 ∨
        a∈gramIntrinsicCoveredEdges R.1 := by
      apply gramRestrictedGapEmbed_admissible (by omega) a R (mask (Fin.last r))
      exact (hmask (Fin.last r)).trans hcov.symm
    have htailmask (j : Fin r) : mask j.castSucc=true ↔
        Fin.castLE (by omega : r ≤ q) j∈gramIntrinsicCoveredEdges Q.1:=hmask j.castSucc
    have htail:=ih t (by omega) (fun j=>mask j.castSucc) C.2.2 htailmask
    change gramIntrinsicCoreSourceValues
      (gramMinimalConfigurationLengthEquiv
        (by have hC:=C.1.isLt;dsimp [t];omega : (q+t)+C.1.val=q+n)
        (gramOrderedGapInsert (by omega) a C.1.val
          (gramRestrictedGapEmbed (mask (Fin.last r)) C.1.val C.2.1) R)).1=_
    rw [gramMinimalConfigurationLengthEquiv_sourceValues,
      gramOrderedGapInsert_sourceValues_of_admissible _ _ _ _ _ hadmiss,htail,Finset.image_image]
    apply Finset.image_congr
    intro x _
    exact gramOrderedGapArraySourceMap_shift r t C.1.val T x

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `ascending_decoder` -/

section

/-! # The actual fixed terminal mask controls the original decoder

The mask is computed from the actual old covered edges. The restricted
independent array then gives the literal source image and sorted prefix,
with exact original finite-label weight and deficit. No independent
mask choice or original-family counting identity is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 noncomputable def gramActualCoreSourceMask {q : ℕ} (Q : GramMinimalConfiguration q) (j : Fin q) : Bool :=
  decide (j∈gramIntrinsicCoveredEdges Q.1)

 theorem gramActualCoreSourceMask_eq_true {q : ℕ} (Q : GramMinimalConfiguration q) (j : Fin q) :
    gramActualCoreSourceMask Q j=true ↔ j∈gramIntrinsicCoveredEdges Q.1 := by
  simp [gramActualCoreSourceMask]

 noncomputable def gramRestrictedAscendingDecode (r n : ℕ) {q : ℕ} (hq : 0 < q)
    (hr : r ≤ q) (Q : GramMinimalConfiguration q)
    (C : GramRestrictedGapArray r n (fun j=>gramActualCoreSourceMask Q (Fin.castLE hr j))) :
    GramMinimalConfiguration (q+n) :=
  gramAscendingGapArrayInsert r n hq hr (gramRestrictedGapArrayEmbed r n _ C) Q

 theorem gramRestrictedAscendingDecode_deficit (r n : ℕ) {q : ℕ} (hq : 0 < q)
    (hr : r ≤ q) (Q : GramMinimalConfiguration q)
    (C : GramRestrictedGapArray r n (fun j=>gramActualCoreSourceMask Q (Fin.castLE hr j))) :
    gramDimensionDeficit (gramRestrictedAscendingDecode r n hq hr Q C).1=gramDimensionDeficit Q.1 :=
  gramAscendingGapArrayInsert_deficit r n hq hr _ Q

 theorem gramRestrictedAscendingDecode_weight (r n : ℕ) {q : ℕ} (hq : 0 < q)
    (hr : r ≤ q) (Q : GramMinimalConfiguration q)
    (C : GramRestrictedGapArray r n (fun j=>gramActualCoreSourceMask Q (Fin.castLE hr j))) (d m : ℕ) :
    gramMinimalColorWeight (gramRestrictedAscendingDecode r n hq hr Q C) d m=
      gramRestrictedGapArrayWeight d m r n _ C*gramMinimalColorWeight Q d m := by
  rw [gramRestrictedAscendingDecode,gramAscendingGapArrayInsert_weight,gramRestrictedGapArrayEmbed_weight]

 theorem gramRestrictedAscendingDecode_sourceValues (r n : ℕ) {q : ℕ} (hq : 0 < q)
    (hr : r ≤ q) (Q : GramMinimalConfiguration q)
    (C : GramRestrictedGapArray r n (fun j=>gramActualCoreSourceMask Q (Fin.castLE hr j))) :
    gramIntrinsicCoreSourceValues (gramRestrictedAscendingDecode r n hq hr Q C).1=
      (gramIntrinsicCoreSourceValues Q.1).image
        (gramOrderedGapArraySourceMap r n (gramRestrictedGapArrayEmbed r n _ C)) := by
  apply gramAscendingRestrictedGapArrayInsert_sourceValues
  intro j
  exact gramActualCoreSourceMask_eq_true Q _

 theorem gramSourcePorts_image_of_sourceValues {q k : ℕ}
    (A : GramMinimalConfiguration k) (Q : GramMinimalConfiguration q) (f : Fin q → Fin k)
    (g : ℕ → ℕ) (hf : ∀j,(f j).val=g j.val)
    (hs : gramIntrinsicCoreSourceValues A.1=(gramIntrinsicCoreSourceValues Q.1).image g) :
    gramIntrinsicCoreSourcePorts A.1=(gramIntrinsicCoreSourcePorts Q.1).image f := by
  apply Finset.image_injective (Fin.val_injective : Function.Injective (@Fin.val k))
  rw [Finset.image_image]
  calc
    _=(gramIntrinsicCoreSourcePorts Q.1).image (fun j=>g j.val):=by
      simpa only [gramIntrinsicCoreSourceValues,Finset.image_image,Function.comp_def] using hs
    _=_:=Finset.image_congr (fun j _=>(hf j).symm)

 theorem gramRestrictedAscendingDecode_source_image (r n : ℕ) {q : ℕ} (hq : 0 < q)
    (hr : r ≤ q) (Q : GramMinimalConfiguration q)
    (C : GramRestrictedGapArray r n (fun j=>gramActualCoreSourceMask Q (Fin.castLE hr j))) :
    gramIntrinsicCoreSourcePorts (gramRestrictedAscendingDecode r n hq hr Q C).1=
      (gramIntrinsicCoreSourcePorts Q.1).image
        (gramOrderedGapArraySourceEmbedding r n hr (gramRestrictedGapArrayEmbed r n _ C)) :=
  gramSourcePorts_image_of_sourceValues _ Q _ _ (fun _=>rfl)
    (gramRestrictedAscendingDecode_sourceValues r n hq hr Q C)

 theorem gramCoreSourceOrderEmbedding_of_image {q k : ℕ}
    (A : GramMinimalConfiguration k) (hP : GramRootedCoreSourceSlice q A)
    (E : Fin q ↪ Fin k) (hmono : StrictMono E)
    (himage : gramIntrinsicCoreSourcePorts A.1=Finset.univ.image E) (j : Fin q) :
    gramCoreSourceOrderEmbedding A hP j=E j := by
  have he : (fun x=>E x)=(gramIntrinsicCoreSourcePorts A.1).orderEmbOfFin hP.1:=by
    apply Finset.orderEmbOfFin_unique hP.1
    · intro x
      rw [himage]
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
    · exact hmono
  exact congrFun he.symm j

 theorem gramRestrictedAscendingDecode_source_prefix (r n : ℕ) {q : ℕ} (hq : 0 < q)
    (hr : r ≤ q) (Q : GramMinimalConfiguration q)
    (hfull : ∀v : GramIntrinsicDamagedVertex Q.1,GramIntrinsicBridgeCore Q.1 v)
    (C : GramRestrictedGapArray r n (fun j=>gramActualCoreSourceMask Q (Fin.castLE hr j))) :
    GramCoreSourcePrefix q r n (gramRestrictedAscendingDecode r n hq hr Q C) := by
  let A:=gramRestrictedAscendingDecode r n hq hr Q C
  let G:=gramRestrictedGapArrayEmbed r n _ C
  let E:=gramOrderedGapArraySourceEmbedding r n hr G
  have hports : gramIntrinsicCoreSourcePorts A.1=Finset.univ.image E:=by
    rw [gramRestrictedAscendingDecode_source_image,gramIntrinsicCoreSourcePorts_eq_univ Q.1 hfull]
  have hP : GramRootedCoreSourceSlice q A:=by
    refine ⟨?_,E ⟨0,hq⟩,?_,?_⟩
    · rw [hports,Finset.card_image_of_injective _ E.injective,Finset.card_univ,Fintype.card_fin]
    · exact gramOrderedGapArraySourceMap_zero r n G
    · rw [hports]
      exact Finset.mem_image.mpr ⟨⟨0,hq⟩,Finset.mem_univ _,rfl⟩
  refine ⟨hP,?_⟩
  intro j hj
  rw [gramCoreSourceOrderEmbedding_of_image A hP E
    (gramOrderedGapArraySourceEmbedding_strictMono r n hr G) hports j]
  exact gramOrderedGapArraySourceMap_above r n G j.val hj

 theorem gramRestrictedAscendingDecode_order (r n : ℕ) {q : ℕ} (hq : 0 < q)
    (hr : r ≤ q) (Q : GramMinimalConfiguration q)
    (hfull : ∀v : GramIntrinsicDamagedVertex Q.1,GramIntrinsicBridgeCore Q.1 v)
    (C : GramRestrictedGapArray r n (fun j=>gramActualCoreSourceMask Q (Fin.castLE hr j)))
    (hP : GramRootedCoreSourceSlice q (gramRestrictedAscendingDecode r n hq hr Q C)) (j : Fin q) :
    gramCoreSourceOrderEmbedding (gramRestrictedAscendingDecode r n hq hr Q C) hP j=
      gramOrderedGapArraySourceEmbedding r n hr (gramRestrictedGapArrayEmbed r n _ C) j := by
  apply gramCoreSourceOrderEmbedding_of_image
  · exact gramOrderedGapArraySourceEmbedding_strictMono r n hr _
  · rw [gramRestrictedAscendingDecode_source_image,gramIntrinsicCoreSourcePorts_eq_univ Q.1 hfull]

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `ascending_rank` -/

section

/-! # Actual source ranks recover restricted ascending head lengths

The sources are literal original positions. Their sorted enumeration
comes from the proved actual source image. Both arbitrary generated bases
are all-core; they may have unrelated intrinsic marks and clean masks.
No empty-attachment, parity, or family-reconstruction premise is used.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

/-- Original source rank in an actual arbitrary-q restricted decoder. -/
theorem gramRestrictedAscendingDecode_source_rank (r n : ℕ) {q : ℕ} (hq : 0 < q)
    (hr : r ≤ q) (Q : GramMinimalConfiguration q)
    (hfull : ∀v : GramIntrinsicDamagedVertex Q.1,GramIntrinsicBridgeCore Q.1 v)
    (C : GramRestrictedGapArray r n (fun j=>gramActualCoreSourceMask Q (Fin.castLE hr j)))
    (hP : GramRootedCoreSourceSlice q (gramRestrictedAscendingDecode r n hq hr Q C)) (j : Fin q) :
    (gramCoreSourceOrderEmbedding (gramRestrictedAscendingDecode r n hq hr Q C) hP j).val=
      gramOrderedGapArraySourceMap r n (gramRestrictedGapArrayEmbed r n _ C) j.val := by
  exact congrArg (fun z : Fin (q+n) => z.val)
    (gramRestrictedAscendingDecode_order r n hq hr Q hfull C hP j)

/-- The next unfilled source and its genuine cyclic successor are
adjacent original sources, including the last-to-root-zero case. -/
theorem gramRestrictedAscendingDecode_adjacent_sources (r n : ℕ) {q : ℕ} (hq : 0 < q)
    (hr : r < q) (Q : GramMinimalConfiguration q)
    (hfull : ∀v : GramIntrinsicDamagedVertex Q.1,GramIntrinsicBridgeCore Q.1 v)
    (C : GramRestrictedGapArray r n (fun j=>gramActualCoreSourceMask Q (Fin.castLE (Nat.le_of_lt hr) j))) :
    let A:=gramRestrictedAscendingDecode r n hq (Nat.le_of_lt hr) Q C
    let i : Fin (q+n):=⟨r+n,by omega⟩
    i∈gramIntrinsicCoreSourcePorts A.1 ∧
      OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts A.1 := by
  let A:=gramRestrictedAscendingDecode r n hq (Nat.le_of_lt hr) Q C
  let i : Fin (q+n):=⟨r+n,by omega⟩
  obtain ⟨hP,hsuffix⟩:=gramRestrictedAscendingDecode_source_prefix r n hq (Nat.le_of_lt hr) Q hfull C
  have hi : gramCoreSourceOrderEmbedding A hP ⟨r,hr⟩=i :=
    Fin.ext (hsuffix ⟨r,hr⟩ le_rfl)
  constructor
  · have hm : gramCoreSourceOrderEmbedding A hP ⟨r,hr⟩∈gramIntrinsicCoreSourcePorts A.1 :=
      gramCoreSourceOrderEmbedding_mem A hP ⟨r,hr⟩
    rw [hi] at hm
    exact hm
  · by_cases hn : r+1 < q
    · have he : OriginalEstimatesProof.nextIndex i=gramCoreSourceOrderEmbedding A hP ⟨r+1,hn⟩ := by
        apply Fin.ext
        change (r+n+1)%(q+n)=(gramCoreSourceOrderEmbedding A hP ⟨r+1,hn⟩).val
        have hnext : (gramCoreSourceOrderEmbedding A hP ⟨r+1,hn⟩).val=r+1+n :=
          hsuffix ⟨r+1,hn⟩ (Nat.le_succ r)
        rw [Nat.mod_eq_of_lt (by omega : r+n+1 < q+n),hnext]
        omega
      have hm : gramCoreSourceOrderEmbedding A hP ⟨r+1,hn⟩∈gramIntrinsicCoreSourcePorts A.1 :=
        gramCoreSourceOrderEmbedding_mem A hP ⟨r+1,hn⟩
      rw [←he] at hm
      exact hm
    · obtain ⟨z,hz0,hz⟩:=hP.2
      have he : OriginalEstimatesProof.nextIndex i=z := by
        apply Fin.ext
        change (r+n+1)%(q+n)=z.val
        rw [show r+n+1=q+n by omega,Nat.mod_self,hz0]
      rw [←he] at hz
      exact hz

/-- Equality of two genuine original outputs forces equality of the
highest active decoration lengths, even when their actual base masks
differ. Sorted original source positions determine the length. -/
theorem gramRestrictedAscendingDecode_equal_head_length (r n : ℕ) {q : ℕ} (hq : 0 < q)
    (hr : r+1 ≤ q) (B R : GramMinimalConfiguration q)
    (hfullB : ∀v : GramIntrinsicDamagedVertex B.1,GramIntrinsicBridgeCore B.1 v)
    (hfullR : ∀v : GramIntrinsicDamagedVertex R.1,GramIntrinsicBridgeCore R.1 v)
    (C : GramRestrictedGapArray (r+1) n (fun j=>gramActualCoreSourceMask B (Fin.castLE hr j)))
    (D : GramRestrictedGapArray (r+1) n (fun j=>gramActualCoreSourceMask R (Fin.castLE hr j)))
    (he : gramRestrictedAscendingDecode (r+1) n hq hr B C=
      gramRestrictedAscendingDecode (r+1) n hq hr R D) : C.1.val=D.1.val := by
  let GC:=gramRestrictedGapArrayEmbed (r+1) n _ C
  let GD:=gramRestrictedGapArrayEmbed (r+1) n _ D
  let F:=gramOrderedGapArraySourceEmbedding (r+1) n hr GC
  let G:=gramOrderedGapArraySourceEmbedding (r+1) n hr GD
  have hC : gramIntrinsicCoreSourcePorts (gramRestrictedAscendingDecode (r+1) n hq hr B C).1=
      Finset.univ.image F := by
    rw [gramRestrictedAscendingDecode_source_image,gramIntrinsicCoreSourcePorts_eq_univ B.1 hfullB]
  have hD : gramIntrinsicCoreSourcePorts (gramRestrictedAscendingDecode (r+1) n hq hr R D).1=
      Finset.univ.image G := by
    rw [gramRestrictedAscendingDecode_source_image,gramIntrinsicCoreSourcePorts_eq_univ R.1 hfullR]
  have himage : Finset.univ.image F=Finset.univ.image G := hC.symm.trans
    ((congrArg (fun A : GramMinimalConfiguration (q+n)=>gramIntrinsicCoreSourcePorts A.1) he).trans hD)
  have hc : (Finset.univ.image F).card=q := by
    rw [Finset.card_image_of_injective _ F.injective,Finset.card_univ,Fintype.card_fin]
  have hF : (fun j=>F j)=(Finset.univ.image F).orderEmbOfFin hc :=
    Finset.orderEmbOfFin_unique hc (fun j=>Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      (gramOrderedGapArraySourceEmbedding_strictMono (r+1) n hr GC)
  have hG : (fun j=>G j)=(Finset.univ.image F).orderEmbOfFin hc := by
    apply Finset.orderEmbOfFin_unique hc
    · intro j
      rw [himage]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    · exact gramOrderedGapArraySourceEmbedding_strictMono (r+1) n hr GD
  have hval := congrArg (fun z : Fin (q+n) => z.val)
    (congrFun (hF.trans hG.symm) (⟨r,by omega⟩ : Fin q))
  change gramOrderedGapArraySourceMap (r+1) n GC r=gramOrderedGapArraySourceMap (r+1) n GD r at hval
  rw [gramOrderedGapArraySourceMap_last,gramOrderedGapArraySourceMap_last] at hval
  change r+(n-C.1.val)=r+(n-D.1.val) at hval
  have hc' := C.1.isLt
  have hd' := D.1.isLt
  omega

end EllipsoidFitting.Graph.CompressedLiftGram

end
