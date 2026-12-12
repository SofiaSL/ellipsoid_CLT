import graph.offdiag.gram.core.source
import graph.offdiag.gram.whole.unit_normalization_transport
import graph.offdiag.gram.sample.attachment_normalization_step

/-! # Actual normalization to a bare original cycle

Strong induction uses genuine interval restrictions and a genuine covered
singleton inverse. The output reconstructs every original colored mate
and its terminal source image is exactly the original core source set.
This is a terminating faithful history, without a sharp history count or
an independent ordered-gap family assertion.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem exists_gramCoreSourceNormalizationCode (k : ℕ) :
    ∀ (p : GramWickPattern k) (W : GramPatternPairing p),
      gramMinimalPattern W=p → 0< k → gramIntrinsicCoreAttachments p=∅ →
      0< gramDimensionDeficit p →
      ∃ R : GramCoreSourceNormalizationCode k,
        R.decodeRaw=W.val ∧ gramIntrinsicCoreSourcePorts p=
          Finset.univ.image R.terminalSourceEmbedding := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p W hmin hk hA hδ
    have hcoord : gramCoordinateSetoid W.val=p.coordinate :=
      congrArg GramWickPattern.coordinate hmin
    by_cases hfull : ∀v : GramIntrinsicDamagedVertex p,GramIntrinsicBridgeCore p v
    · obtain ⟨ell,hell,he⟩ := gramBareCore_even_original_length p W hcoord hk hfull hA
      have he' : k=ell+ell := by omega
      clear he
      subst k
      let C : GramBareCycleConfiguration ell := ⟨⟨p,W,hmin⟩,hfull,hA⟩
      let j : Fin (ell+ell) := ⟨0,by omega⟩
      let R := gramBareCoreSourceNormalizationCode ell hell C j
      refine ⟨R,congrArg Prod.fst (gramBareCoreSourceNormalizationCode_decode ell hell C j),?_⟩
      rw [gramIntrinsicCoreSourcePorts_eq_univ p hfull]
      change (Finset.univ : Finset (Fin (ell+ell)))=Finset.univ.image id
      exact Finset.image_id.symm
    · obtain ⟨v0⟩ := gramIntrinsicCore_nonempty_of_positive_deficit p W hcoord hk hA hδ
      rcases gramIntrinsicCore_erasure_boundary_cases p hk v0 hfull with hsample|hblock
      · obtain ⟨a,b,hab,ha,hb⟩ := hsample
        let I := gramIntrinsicSampleAttachmentClosedInterval p W hk a (.inr b) hab ha hb
        let V := I.exteriorPairing p W hk a (.inr b) hab ha hb
        have hlt : I.length< k := I.length_lt p W hmin hk a (.inr b) hab ha hb
        have hsmall : k-I.length< k := by have hp := I.positive;omega
        have hpos : 0< k-I.length := by omega
        have hAchild : gramIntrinsicCoreAttachments (gramMinimalPattern V)=∅ :=
          I.exterior_attachments_empty p W hmin hk a (.inr b) hab ha hb hA
        have hδchild : 0< gramDimensionDeficit (gramMinimalPattern V) := by
          rw [←I.deficit_eq_exterior p W hmin hk a (.inr b) hab ha hb]
          exact hδ
        obtain ⟨child,hraw,hports⟩ := ih (k-I.length) hsmall (gramMinimalPattern V)
          (gramMinimalPairing V) rfl hpos hAchild hδchild
        let R := I.prependNormalizationCode p W hmin hk a (.inr b) hab ha hb child
        refine ⟨R,?_,?_⟩
        · change gramClosedIntervalGlue hk I.start I.bound
            (I.pairing p W hk a (.inr b) hab ha hb).val child.decodeRaw=W.val
          rw [hraw]
          exact I.rebuild_raw p W hk a (.inr b) hab ha hb
        · rw [I.coreSourcePorts_eq_image p W hmin hk a (.inr b) hab ha hb,hports,
            Finset.image_image]
          rfl
      · obtain ⟨b,a,hba,hb,ha⟩ := hblock
        have hdirty := gramPureCore_dirty_original_edges_eq_empty p W hcoord hk hA
        cases b with
        | inr d =>
          have hz : (gramIntrinsicDirtyOriginalEdges p).card=0 := by
            simpa only [Finset.card_empty] using congrArg Finset.card hdirty
          have hp : 0<(gramIntrinsicDirtyOriginalEdges p).card :=
            Finset.card_pos.mpr ⟨d.val,d.property⟩
          omega
        | inl B =>
          have hbridge : (gramIntrinsicDamagedGraph p).IsBridge
              s(Sum.inl (Quotient.mk p.sample a),Sum.inr (Sum.inl B)) := by
            simpa only [Sym2.eq_swap] using gramIntrinsicCore_boundary_isBridge p _ _ hba ha
          let I := gramWholeOffcoreSampleInterval p W hk a (.inl B) hba.symm hbridge
          let V := I.unitErasedPairing p W hmin hk a B hba hb ha
          have hqlen := I.exterior_length_two_le p W hk a B hba hb ha hmin
          have hsmall : k-I.length-1< k := by have hp := I.length_lt;omega
          have hpos : 0< k-I.length-1 := by omega
          have hAchild : gramIntrinsicCoreAttachments (I.unitErasedPattern p W hmin hk a B hba hb ha)=∅ :=
            I.unit_attachments_empty p W hmin hk a B hba hb ha hA
          have hδchild : 0< gramDimensionDeficit (I.unitErasedPattern p W hmin hk a B hba hb ha) := by
            rw [←I.unit_deficit_eq_all p W hmin hk a B hba hb ha]
            exact hδ
          obtain ⟨child,hraw,hports⟩ := ih (k-I.length-1) hsmall
            (I.unitErasedPattern p W hmin hk a B hba hb ha) V
            (I.unitErasedPairing_minimal p W hmin hk a B hba hb ha) hpos hAchild hδchild
          have hraw' : child.decodeRaw=I.unitErasedRaw p W hmin hk a B hba hb ha :=
            hraw.trans (I.unitErasedPairing_raw p W hmin hk a B hba hb ha)
          let R := I.prependUnitNormalizationCode p W hmin hk a B hba hb ha child
          refine ⟨R,I.prependUnitNormalizationCode_decodeRaw p W hmin hk a B hba hb ha child hraw',?_⟩
          rw [I.unit_coreSourcePorts_eq_image p W hmin hk a B hba hb ha,hports,
            Finset.image_image]
          rfl

/-- Any actual retained outgoing root is obtained by changing only the
terminal bare root. All original colored mates remain unchanged. -/
 theorem exists_gramCoreSourceRootedNormalizationCode {k : ℕ}
    (C : GramCoreSourceRootedConfiguration k)
    (hA : gramIntrinsicCoreAttachments C.1.1=∅) :
    ∃ R : GramCoreSourceNormalizationCode k,R.decode=gramCoreSourceRootedRaw C := by
  classical
  let p := C.1.1
  let W := C.1.2.val
  have hmin : gramMinimalPattern W=p := C.1.2.property
  have hi : C.2.val∈gramIntrinsicCoreSourcePorts p := C.2.property
  have hk : 0< k := lt_of_le_of_lt (Nat.zero_le C.2.val.val) C.2.val.isLt
  let v0 : GramIntrinsicCoreVertex p :=
    ⟨.inl (Quotient.mk p.sample C.2.val),(mem_gramIntrinsicCoreSourcePorts p _).mp hi |>.1⟩
  have hδ : gramDimensionDeficit p=2 :=
    gramPureCore_dimensionDeficit_eq_two p W (congrArg GramWickPattern.coordinate hmin) hk hA v0
  obtain ⟨R,hraw,hports⟩ := exists_gramCoreSourceNormalizationCode k p W hmin hk hA (by omega)
  have hi' : C.2.val∈Finset.univ.image R.terminalSourceEmbedding :=
    (congrArg (fun S : Finset (Fin k) => C.2.val∈S) hports).mp hi
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi'
  refine ⟨R.withTerminalRoot j,?_⟩
  rw [R.withTerminalRoot_decode j,hraw,hj]
  rfl

abbrev GramAttachmentFreeSourceConfiguration (k : ℕ) :=
  {C : GramCoreSourceRootedConfiguration k // gramIntrinsicCoreAttachments C.1.1=∅}

noncomputable def gramActualCoreSourceNormalizationCode {k : ℕ}
    (C : GramAttachmentFreeSourceConfiguration k) : GramCoreSourceNormalizationCode k :=
  Classical.choose (exists_gramCoreSourceRootedNormalizationCode C.val C.property)

 theorem gramActualCoreSourceNormalizationCode_decode {k : ℕ}
    (C : GramAttachmentFreeSourceConfiguration k) :
    (gramActualCoreSourceNormalizationCode C).decode=gramCoreSourceRootedRaw C.val :=
  Classical.choose_spec (exists_gramCoreSourceRootedNormalizationCode C.val C.property)

/-- Equal actual normalization records recover the generated pattern,
its original colored mate, and its original outgoing root. -/
 theorem gramActualCoreSourceNormalizationCode_injective {k : ℕ} :
    Function.Injective (gramActualCoreSourceNormalizationCode (k := k)) := by
  intro C D h
  apply Subtype.ext
  apply gramCoreSourceRootedRaw_injective
  calc
    gramCoreSourceRootedRaw C.val=(gramActualCoreSourceNormalizationCode C).decode :=
      (gramActualCoreSourceNormalizationCode_decode C).symm
    _=(gramActualCoreSourceNormalizationCode D).decode :=
      congrArg GramCoreSourceNormalizationCode.decode h
    _=gramCoreSourceRootedRaw D.val := gramActualCoreSourceNormalizationCode_decode D

end EllipsoidFitting.Graph.CompressedLiftGram
