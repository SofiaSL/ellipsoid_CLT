import graph.offdiag.gram.restricted.ascending_rank
import graph.offdiag.gram.marked.prefix_decoder_exists
import graph.offdiag.gram.ordered.covered_gap

/-!
# Core family equiv

This module collects the following parts, each in its own section:

- `prefix_decoder_exists`: Whole original coverage by the terminal's computed restricted family
- `core_family_injective`: Joint recovery of the actual terminal and its fixed-mask array
- `core_family_equiv`: Exact original rooted arbitrary-core coefficient identity
-/

/-! ## `prefix_decoder_exists` -/

section

/-! # Whole original coverage by the terminal's computed restricted family

At each actual source gap, dirty old-source status forces zero units.
Unconditional reflected coverage identifies that status with the actual
retained terminal source. Thus every original word has a record in the
fixed-mask family; the mask is not an independent choice or output filter.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem exists_gramRestrictedAscendingDecode_all_core (s r n : ℕ) (hs : 0 < s)
    (hr : r ≤ s) (A : GramMinimalConfiguration (s+n))
    (hA : GramCoreSourcePrefix s r n A) :
    ∃B : GramActualAllCoreConfiguration s,
      ∃C : GramRestrictedGapArray r n (fun j=>gramActualCoreSourceMask B.val (Fin.castLE hr j)),
        gramRestrictedAscendingDecode r n hs hr B.val C=A := by
  induction r generalizing n with
  | zero =>
    have hn:=gramCoreSourcePrefix_zero_length A hA
    subst n
    have hFull:=gramCoreSourcePrefix_zero_all_core A hA
    exact ⟨⟨A,hFull⟩,(),rfl⟩
  | succ r ih =>
    obtain ⟨hP,hsuffix⟩:=hA
    have hrl : r < s:=by omega
    let hk : 0 < s+n:=by omega
    let a:=gramCoreSourceOrderEmbedding A hP ⟨r,hrl⟩
    let L:=r+n-a.val+1
    have hgeom:=gramCoreSourcePrefix_head_gap A hP hsuffix hrl
    change 0 < L ∧ a.val+L ≤ s+n ∧
      a∈gramIntrinsicCoreSourcePorts A.1 ∧
      gramChronologicalEdgeAt hk a L∈gramIntrinsicCoreSourcePorts A.1 ∧
      (∀j : ℕ,0 < j → j < L → gramChronologicalEdgeAt hk a j∉gramIntrinsicCoreSourcePorts A.1) ∧
      L-1 ≤ n ∧ a.val+(L-1)=r+n at hgeom
    obtain ⟨hL,hwrap,ha,hend,havoid,ht,hhead⟩:=hgeom
    obtain ⟨q,hq,hlen,i,hi,C,Q,hrec,hS,_hδ,_hcover,hdirty⟩:=
      exists_gramOriginalMarkedSourceGapInsert A hk a L hL hwrap ha hend havoid
    let t:=L-1
    have hqeq : q=s+(n-t):=by dsimp [t];omega
    let Q':=gramMinimalConfigurationLengthEquiv hqeq Q
    let i' : Fin (s+(n-t)):=⟨r+(n-t),by omega⟩
    have hi' : i'.val=i.val:=by change r+(n-t)=i.val;dsimp [t];omega
    have hS' : gramIntrinsicCoreSourceValues A.1=(gramIntrinsicCoreSourceValues (Q').1).image
        (gramSourceAfterShift a.val t) := by
      rw [gramMinimalConfigurationLengthEquiv_sourceValues]
      exact hS
    have hPrefix : GramCoreSourcePrefix s r (n-t) Q':=
      gramCoreSourcePrefix_of_gap_erasure A hP hsuffix hrl ht hhead Q' hS'
    obtain ⟨B,T,hT⟩:=ih (n-t) (by omega) Q' hPrefix
    let j : Fin s:=⟨r,hrl⟩
    have hcoverCast : i'∈gramIntrinsicCoveredEdges (Q').1 ↔ i∈gramIntrinsicCoveredEdges Q.1:=
      decorationCovered_cast hqeq Q i i' hi'
    have hcoverBase : i'∈gramIntrinsicCoveredEdges (Q').1 ↔ j∈gramIntrinsicCoveredEdges B.val.1:=by
      let G:=gramRestrictedGapArrayEmbed r (n-t) _ T
      have hh:=gramAscendingGapArrayInsert_covered_retained r (n-t) hs (by omega) G B.val j
      have he : gramOrderedGapArraySourceEmbedding r (n-t) (by omega) G j=i':=by
        apply Fin.ext
        exact gramOrderedGapArraySourceMap_above r (n-t) G r le_rfl
      rw [he] at hh
      change i'∈gramIntrinsicCoveredEdges (gramRestrictedAscendingDecode r (n-t) hs (by omega) B.val T).1 ↔
        j∈gramIntrinsicCoveredEdges B.val.1 at hh
      rw [hT] at hh
      exact hh
    have hadmiss : gramActualCoreSourceMask B.val j=true ∨ C.1.val=0:=by
      by_cases hc : i∈gramIntrinsicCoveredEdges Q.1
      · exact Or.inl ((gramActualCoreSourceMask_eq_true B.val j).mpr
          (hcoverBase.mp (hcoverCast.mpr hc)))
      · apply Or.inr
        apply hdirty
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hc⟩
    obtain ⟨D,hD⟩:=(gramRestrictedGapEmbed_image (gramActualCoreSourceMask B.val j) t C).mpr hadmiss
    let F : GramRestrictedGapArray (r+1) n
        (fun j=>gramActualCoreSourceMask B.val (Fin.castLE hr j)):=⟨⟨t,by dsimp [t];omega⟩,D,T⟩
    refine ⟨B,F,?_⟩
    change gramMinimalConfigurationLengthEquiv
        (by dsimp [t];omega : (s+(n-t))+t=s+n)
        (gramOrderedGapInsert (by omega) i' t
          (gramRestrictedGapEmbed (gramActualCoreSourceMask B.val j) t D)
          (gramRestrictedAscendingDecode r (n-t) hs (by omega) B.val T))=A
    rw [hD,hT]
    change gramMinimalConfigurationLengthEquiv
        (by dsimp [t];omega : (s+(n-t))+t=s+n)
        (gramOrderedGapInsert (by omega) i' t C (gramMinimalConfigurationLengthEquiv hqeq Q))=A
    rw [←gramOrderedGapInsert_parent_transport hq (by omega) hqeq i i' hi'.symm t C Q,
      gramMinimalConfigurationLengthEquiv_trans]
    exact hrec

 theorem exists_gramRootedAllCoreRestrictedDecode (q n : ℕ) (hq : 0 < q)
    (A : GramMinimalConfiguration (q+n)) (hA : GramRootedCoreSourceSlice q A) :
    ∃B : GramActualAllCoreConfiguration q,
      ∃C : GramRestrictedGapArray q n (fun j=>gramActualCoreSourceMask B.val j),
        gramRestrictedAscendingDecode q n hq le_rfl B.val C=A ∧
          gramDimensionDeficit A.1=gramDimensionDeficit B.val.1 := by
  obtain ⟨B,C,he⟩:=exists_gramRestrictedAscendingDecode_all_core q q n hq le_rfl A
    ((gramCoreSourcePrefix_full q n A).mpr hA)
  refine ⟨B,C,he,?_⟩
  have hd:=congrArg (fun U : GramMinimalConfiguration (q+n)=>gramDimensionDeficit U.1) he
  rw [gramRestrictedAscendingDecode_deficit] at hd
  exact hd.symm

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_family_injective` -/

section

/-! # Joint recovery of the actual terminal and its fixed-mask array

The sorted actual sources recover each highest decoration length. The
proved admissible local inverse recovers its full record and smaller
word. Induction then recovers the actual all-core terminal, hence its
computed mask. The mask is never an independent choice.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 theorem gramRestrictedAscendingDecode_next_admissible (r n s : ℕ) {q : ℕ} (hq : 0 < q)
    (hr : r < q) (Q : GramMinimalConfiguration q)
    (C : GramRestrictedGapArray r n (fun j=>gramActualCoreSourceMask Q (Fin.castLE (Nat.le_of_lt hr) j)))
    (H : GramRestrictedGapDecoration (gramActualCoreSourceMask Q ⟨r,hr⟩) s) :
    (gramRestrictedGapEmbed _ s H).1.val=0 ∨
      (⟨r+n,by omega⟩ : Fin (q+n))∈gramIntrinsicCoveredEdges
        (gramRestrictedAscendingDecode r n hq (Nat.le_of_lt hr) Q C).1 := by
  let j : Fin q:=⟨r,hr⟩
  let G:=gramRestrictedGapArrayEmbed r n _ C
  have hc:=gramAscendingGapArrayInsert_covered_retained r n hq (Nat.le_of_lt hr) G Q j
  have he : gramOrderedGapArraySourceEmbedding r n (Nat.le_of_lt hr) G j=
      (⟨r+n,by omega⟩ : Fin (q+n)):=by
    apply Fin.ext
    exact gramOrderedGapArraySourceMap_above r n G r le_rfl
  rw [he] at hc
  apply gramRestrictedGapEmbed_admissible (by omega) _ _ _
  exact (gramActualCoreSourceMask_eq_true Q j).trans hc.symm

 abbrev GramRestrictedCorePrefixCode (q r n : ℕ) (hr : r ≤ q) :=
  ΣB : GramActualAllCoreConfiguration q,
    GramRestrictedGapArray r n (fun j=>gramActualCoreSourceMask B.val (Fin.castLE hr j))

 noncomputable def gramRestrictedCorePrefixDecode (q r n : ℕ) (hq : 0 < q) (hr : r ≤ q)
    (X : GramRestrictedCorePrefixCode q r n hr) : GramMinimalConfiguration (q+n) :=
  gramRestrictedAscendingDecode r n hq hr X.1.val X.2

 theorem gramRestrictedCorePrefixDecode_injective (q r n : ℕ) (hq : 0 < q) (hr : r ≤ q) :
    Function.Injective (gramRestrictedCorePrefixDecode q r n hq hr) := by
  induction r generalizing n with
  | zero =>
    intro X Y he
    rcases X with ⟨B,C⟩
    rcases Y with ⟨R,D⟩
    cases n with
    | zero =>
      have hBR : B=R:=Subtype.ext he
      cases hBR
      have hCD : C=D:=@Subsingleton.elim Unit (inferInstance : Subsingleton Unit) C D
      cases hCD
      rfl
    | succ n => exact Empty.elim C
  | succ r ih =>
    intro X Y he
    rcases X with ⟨B,C⟩
    rcases Y with ⟨R,D⟩
    have hhead:=gramRestrictedAscendingDecode_equal_head_length r n hq hr
      B.val R.val B.property R.property C D he
    rcases C with ⟨c,H,T⟩
    rcases D with ⟨d,J,U⟩
    have hcd : c=d:=Fin.ext hhead
    subst d
    let Q:=gramRestrictedAscendingDecode r (n-c.val) hq (by omega) B.val T
    let S:=gramRestrictedAscendingDecode r (n-c.val) hq (by omega) R.val U
    let i : Fin (q+(n-c.val)):=⟨r+(n-c.val),by omega⟩
    have hsQ : i∈gramIntrinsicCoreSourcePorts Q.1 ∧
        OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts Q.1:=
      gramRestrictedAscendingDecode_adjacent_sources r (n-c.val) hq (by omega) B.val B.property T
    have hsS : i∈gramIntrinsicCoreSourcePorts S.1 ∧
        OriginalEstimatesProof.nextIndex i∈gramIntrinsicCoreSourcePorts S.1:=
      gramRestrictedAscendingDecode_adjacent_sources r (n-c.val) hq (by omega) R.val R.property U
    have haH : (gramRestrictedGapEmbed _ c.val H).1.val=0 ∨ i∈gramIntrinsicCoveredEdges Q.1:=
      gramRestrictedAscendingDecode_next_admissible r (n-c.val) c.val hq (by omega) B.val T H
    have haJ : (gramRestrictedGapEmbed _ c.val J).1.val=0 ∨ i∈gramIntrinsicCoveredEdges S.1:=
      gramRestrictedAscendingDecode_next_admissible r (n-c.val) c.val hq (by omega) R.val U J
    have hgap : gramOrderedGapInsert (by omega) i c.val (gramRestrictedGapEmbed _ c.val H) Q=
        gramOrderedGapInsert (by omega) i c.val (gramRestrictedGapEmbed _ c.val J) S := by
      apply (gramMinimalConfigurationLengthEquiv (by have hc:=c.isLt;omega :
        (q+(n-c.val))+c.val=q+n)).injective
      exact he
    obtain ⟨hHJ,hQS⟩:=gramOrderedGapInsert_injective_at_admissible_source (by omega) i c.val
      (gramRestrictedGapEmbed _ c.val H) (gramRestrictedGapEmbed _ c.val J) Q S
      haH haJ hsQ.1 hsQ.2 hsS.1 hsS.2 hgap
    have hTail : (⟨B,T⟩ : GramRestrictedCorePrefixCode q r (n-c.val) (by omega))=⟨R,U⟩:=by
      apply ih (n-c.val) (by omega)
      exact hQS
    have hBR : B=R:=congrArg Sigma.fst hTail
    cases hBR
    have hTU : T=U:=eq_of_heq (Sigma.mk.inj hTail).2
    have hH : H=J:=gramRestrictedGapEmbed_injective _ c.val hHJ
    cases hTU
    cases hH
    rfl

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `core_family_equiv` -/

section

/-! # Exact original rooted arbitrary-core coefficient identity

The mask is computed from each actual terminal. Joint injection and
whole original coverage yield the genuine finite-family bijection. Its
coefficient formula keeps all original weights and permits a signed
function of the preserved deficit.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram

 abbrev GramActualRootedCoreConfiguration (q n : ℕ) :=
  {A : GramMinimalConfiguration (q+n) // GramRootedCoreSourceSlice q A}

 noncomputable instance gramActualRootedCoreConfigurationFintype (q n : ℕ) :
    Fintype (GramActualRootedCoreConfiguration q n):=Fintype.ofFinite _

 noncomputable def gramActualRootedCoreFamilyEquiv (q n : ℕ) (hq : 0 < q) :
    GramRestrictedCorePrefixCode q q n le_rfl ≃ GramActualRootedCoreConfiguration q n :=
  Equiv.ofBijective (fun X=>⟨gramRestrictedCorePrefixDecode q q n hq le_rfl X,
    (gramCoreSourcePrefix_full q n _).mp
      (gramRestrictedAscendingDecode_source_prefix q n hq le_rfl X.1.val X.1.property X.2)⟩)
    ⟨by
      intro X Y he
      apply gramRestrictedCorePrefixDecode_injective q q n hq le_rfl
      exact congrArg Subtype.val he,
    by
      intro A
      obtain ⟨B,C,hC,_⟩:=exists_gramRootedAllCoreRestrictedDecode q n hq A.val A.property
      exact ⟨⟨B,C⟩,Subtype.ext hC⟩⟩

 theorem gramActualRootedCoreConfiguration_weighted_sum (q n : ℕ) (hq : 0 < q)
    (d m : ℕ) (Φ : ℤ → ℝ) :
    (∑A : GramActualRootedCoreConfiguration q n,
      Φ (gramDimensionDeficit A.val.1)*gramMinimalColorWeight A.val d m)=
      ∑B : GramActualAllCoreConfiguration q,
        Φ (gramDimensionDeficit B.val.1)*gramMinimalColorWeight B.val d m*
          PowerSeries.coeff n (∏j : Fin q,
            gramRestrictedGapWeightSeries (gramActualCoreSourceMask B.val j) d m) := by
  calc
    _=∑X : GramRestrictedCorePrefixCode q q n le_rfl,
        Φ (gramDimensionDeficit (gramRestrictedCorePrefixDecode q q n hq le_rfl X).1)*
          gramMinimalColorWeight (gramRestrictedCorePrefixDecode q q n hq le_rfl X) d m :=
      ((gramActualRootedCoreFamilyEquiv q n hq).sum_comp
        (fun A : GramActualRootedCoreConfiguration q n=>
          Φ (gramDimensionDeficit A.val.1)*gramMinimalColorWeight A.val d m)).symm
    _=∑B : GramActualAllCoreConfiguration q,
        Φ (gramDimensionDeficit B.val.1)*gramMinimalColorWeight B.val d m*
          gramRestrictedGapArrayCoefficient q n d m (fun j=>gramActualCoreSourceMask B.val j) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro B _
      change (∑C : GramRestrictedGapArray q n (fun j=>gramActualCoreSourceMask B.val j),
        Φ (gramDimensionDeficit (gramRestrictedAscendingDecode q n hq le_rfl B.val C).1)*
          gramMinimalColorWeight (gramRestrictedAscendingDecode q n hq le_rfl B.val C) d m)=_
      simp_rw [gramRestrictedAscendingDecode_deficit,gramRestrictedAscendingDecode_weight]
      unfold gramRestrictedGapArrayCoefficient
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro C _
      simp only [Fin.castLE_rfl,Function.id_def]
      ring
    _=_:=by
      apply Finset.sum_congr rfl
      intro B _
      rw [gramRestrictedGapArrayCoefficient_eq_coeff_product]

 theorem gramActualRootedCoreConfiguration_weight_sum (q n : ℕ) (hq : 0 < q) (d m : ℕ) :
    (∑A : GramActualRootedCoreConfiguration q n,gramMinimalColorWeight A.val d m)=
      ∑B : GramActualAllCoreConfiguration q,gramMinimalColorWeight B.val d m*
        PowerSeries.coeff n (∏j : Fin q,
          gramRestrictedGapWeightSeries (gramActualCoreSourceMask B.val j) d m) := by
  simpa only [one_mul] using
    gramActualRootedCoreConfiguration_weighted_sum q n hq d m (fun _=>1)

end EllipsoidFitting.Graph.CompressedLiftGram

end
