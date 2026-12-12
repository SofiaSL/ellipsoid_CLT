import graph.offdiag.gram.intrinsic.reflected_segments
import graph.offdiag.gram.ordered.dirty_singleton_family
import graph.offdiag.gram.normalization_mark_maps

/-!
# Fresh slot chart

This module collects the following parts, each in its own section:

- `dirty_source_family`: The actual source-side dirty singleton family
- `dirty_source_marks`: Actual enriched marks of the source-side dirty primitive
- `fresh_mark_transport`: Actual enriched marks through the ordered covered fresh chart
- `fresh_slot_chart`: Original-slot chart for the checked cyclic fresh insertion. This exposes its exact old and new endpoint images, so local closed intervals can be compared with stationary singleton surgery literally.
-/

/-! ## `dirty_source_family` -/

section

/-! # The actual source-side dirty singleton family

Whole-trace reflection conjugates the target-side independent primitive.
The lower record remains an actual proper generated word and one Fin2
orientation. Output membership consists of actual singleton, dirty-edge
and nonloop tests; it is not membership in an assumed decoder image.
The side choice is supplied by the original attachment tag in applications.
-/

open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

theorem gramOriginalSingleton_reflected_iff {k : ℕ} (p : GramWickPattern k) (i : Fin k) :
    (∀j,p.reflected.sample.r i j→ j=i) ↔
      (∀j,p.sample.r (gramSampleReflection k i) j→ j=gramSampleReflection k i) := by
  constructor
  · intro h j hj
    have hr : p.reflected.sample.r i (gramSampleReflection k j) := by
      change p.sample.r (gramSampleReflection k i)
        (gramSampleReflection k (gramSampleReflection k j))
      simpa only [gramSampleReflection_twice] using hj
    have hh := congrArg (gramSampleReflection k) (h _ hr)
    simpa only [gramSampleReflection_twice] using hh
  · intro h j hj
    exact (gramSampleReflection k).injective (h _ hj)

noncomputable def gramOrderedDirtyBaseReflectionEquiv {n : ℕ} (i : Fin (n+1)) :
    GramOrderedDirtyNonloopBase i ≃ GramOrderedDirtyNonloopBase (Fin.rev i) :=
  (gramMinimalConfigurationReflectionEquiv (n+1)).subtypeEquiv (fun Q => by
    change (i∈gramIntrinsicDirtyOriginalEdges Q.1 ∧ ¬Q.1.sample.r i (nextIndex i)) ↔
      (Fin.rev i∈gramIntrinsicDirtyOriginalEdges Q.1.reflected ∧
        ¬Q.1.reflected.sample.r (Fin.rev i) (nextIndex (Fin.rev i)))
    apply and_congr
    · simpa only [Fin.rev_rev] using
        (gramIntrinsicDirtyOriginalEdges_reflected_mem Q.1 (Fin.rev i)).symm
    · change (¬Q.1.sample.r i (nextIndex i)) ↔
        ¬Q.1.sample.r (gramSampleReflection (n+1) (Fin.rev i))
          (gramSampleReflection (n+1) (nextIndex (Fin.rev i)))
      rw [gramReflection_sample_next,←gramReflection_next_rev,Fin.rev_rev]
      apply not_congr
      exact ⟨Q.1.sample.symm,Q.1.sample.symm⟩)

@[simp] theorem gramOrderedDirtyBaseReflectionEquiv_configuration {n : ℕ}
    (i : Fin (n+1)) (Q : GramOrderedDirtyNonloopBase i) :
    (gramOrderedDirtyBaseReflectionEquiv i Q).val=gramMinimalConfigurationReflect Q.val := rfl

def GramOrderedDirtySingletonTests {n : ℕ} (i : Fin (n+1))
    (A : GramMinimalConfiguration (n+2)) : Prop :=
  (∀j,A.1.sample.r (gramOrderedFreshPosition i) j→ j=gramOrderedFreshPosition i) ∧
    gramOrderedFreshPosition i∈gramIntrinsicDirtyOriginalEdges A.1 ∧
      ¬A.1.sample.r i.castSucc (nextIndex (gramOrderedFreshPosition i))

private def dirtySingletonTestsEquiv {n : ℕ} (i : Fin (n+1)) :
    GramOrderedDirtyNonloopSingleton i ≃
      {A : GramMinimalConfiguration (n+2) // GramOrderedDirtySingletonTests i A} where
  toFun A := ⟨A.val.val,A.val.property,A.property⟩
  invFun A := ⟨⟨A.val,A.property.1⟩,A.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def GramOrderedDirtySourceTests {n : ℕ} (i : Fin (n+1))
    (A : GramMinimalConfiguration (n+2)) : Prop :=
  GramOrderedDirtySingletonTests (Fin.rev i) (gramMinimalConfigurationReflect A)

abbrev GramOrderedDirtySourceSingleton {n : ℕ} (i : Fin (n+1)) :=
  {A : GramMinimalConfiguration (n+2) // GramOrderedDirtySourceTests i A}

noncomputable instance gramOrderedDirtySourceSingletonFintype {n : ℕ} (i : Fin (n+1)) :
    Fintype (GramOrderedDirtySourceSingleton i) := Fintype.ofFinite _

/-- Every source-side test is a literal original sample/edge predicate. -/
theorem gramOrderedDirtySourceTests_iff {n : ℕ} (i : Fin (n+1))
    (A : GramMinimalConfiguration (n+2)) :
    GramOrderedDirtySourceTests i A ↔
      (∀j,A.1.sample.r (gramSampleReflection (n+2) (gramOrderedFreshPosition (Fin.rev i))) j→
        j=gramSampleReflection (n+2) (gramOrderedFreshPosition (Fin.rev i))) ∧
      Fin.rev (gramOrderedFreshPosition (Fin.rev i))∈gramIntrinsicDirtyOriginalEdges A.1 ∧
      ¬A.1.sample.r (gramSampleReflection (n+2) (Fin.rev i).castSucc)
        (gramSampleReflection (n+2) (nextIndex (gramOrderedFreshPosition (Fin.rev i)))) := by
  change ((∀j,A.1.reflected.sample.r (gramOrderedFreshPosition (Fin.rev i)) j→
      j=gramOrderedFreshPosition (Fin.rev i)) ∧
    gramOrderedFreshPosition (Fin.rev i)∈gramIntrinsicDirtyOriginalEdges A.1.reflected ∧
    ¬A.1.sample.r (gramSampleReflection (n+2) (Fin.rev i).castSucc)
      (gramSampleReflection (n+2) (nextIndex (gramOrderedFreshPosition (Fin.rev i))))) ↔ _
  rw [gramOriginalSingleton_reflected_iff,gramIntrinsicDirtyOriginalEdges_reflected_mem]

private noncomputable def dirtySourceOutputReflectionEquiv {n : ℕ} (i : Fin (n+1)) :
    {A : GramMinimalConfiguration (n+2) // GramOrderedDirtySingletonTests (Fin.rev i) A} ≃
      GramOrderedDirtySourceSingleton i :=
  (gramMinimalConfigurationReflectionEquiv (n+2)).subtypeEquiv (fun A => by
    change GramOrderedDirtySingletonTests (Fin.rev i) A ↔
      GramOrderedDirtySingletonTests (Fin.rev i)
        (gramMinimalConfigurationReflect (gramMinimalConfigurationReflect A))
    rw [gramMinimalConfigurationReflect_twice])

noncomputable def gramOrderedDirtySourceFamilyEquiv {n : ℕ} (i : Fin (n+1)) :
    (Equiv.Perm (Fin 2)×GramOrderedDirtyNonloopBase i) ≃ GramOrderedDirtySourceSingleton i :=
  (Equiv.prodCongr (Equiv.refl _) (gramOrderedDirtyBaseReflectionEquiv i)).trans
    ((gramOrderedDirtySingletonFamilyEquiv (Fin.rev i)).trans
      ((dirtySingletonTestsEquiv (Fin.rev i)).trans (dirtySourceOutputReflectionEquiv i)))

noncomputable def gramOrderedDirtySourceInsert {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1)) :
    GramMinimalConfiguration (n+2) :=
  gramMinimalConfigurationReflect
    (gramOrderedFreshInsert (Fin.rev i) π (gramMinimalConfigurationReflect Q))

@[simp] theorem gramOrderedDirtySourceFamilyEquiv_configuration {n : ℕ}
    (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (Q : GramOrderedDirtyNonloopBase i) :
    ((gramOrderedDirtySourceFamilyEquiv i) (π,Q)).val=
      gramOrderedDirtySourceInsert i π Q.val := rfl

theorem gramOrderedDirtySourceFamily_raw_injective {n : ℕ} (i : Fin (n+1)) :
    Function.Injective (fun X : Equiv.Perm (Fin 2)×GramOrderedDirtyNonloopBase i =>
      gramMinimalConfigurationRaw ((gramOrderedDirtySourceFamilyEquiv i) X).val) := by
  intro X Y h
  apply (gramOrderedDirtySourceFamilyEquiv i).injective
  apply Subtype.ext
  exact gramMinimalConfigurationRaw_injective h

theorem gramOrderedDirtySourceFamily_rebuild {n : ℕ} (i : Fin (n+1))
    (A : GramOrderedDirtySourceSingleton i) :
    gramOrderedDirtySourceInsert i ((gramOrderedDirtySourceFamilyEquiv i).symm A).1
      ((gramOrderedDirtySourceFamilyEquiv i).symm A).2.val=A.val := by
  let X := (gramOrderedDirtySourceFamilyEquiv i).symm A
  have h := congrArg (fun Z : GramOrderedDirtySourceSingleton i => Z.val)
    ((gramOrderedDirtySourceFamilyEquiv i).apply_symm_apply A)
  change ((gramOrderedDirtySourceFamilyEquiv i) X).val=A.val at h
  have hconfig := gramOrderedDirtySourceFamilyEquiv_configuration i X.1 X.2
  have hp : (X.1,X.2)=X := by cases X;rfl
  rw [hp] at hconfig
  exact hconfig.symm.trans h

@[simp] theorem gramOrderedDirtySourceInsert_deficit {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1)) :
    gramDimensionDeficit (gramOrderedDirtySourceInsert i π Q).1=gramDimensionDeficit Q.1 := by
  change gramDimensionDeficit
    ((gramOrderedFreshInsert (Fin.rev i) π (gramMinimalConfigurationReflect Q)).1.reflected)=_
  rw [gramDimensionDeficit_reflected,gramOrderedFreshInsert_deficit]
  change gramDimensionDeficit (Q.1.reflected)=_
  exact gramDimensionDeficit_reflected Q.1

@[simp] theorem gramOrderedDirtySourceInsert_weight {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1)) (d m : ℕ) :
    gramMinimalColorWeight (gramOrderedDirtySourceInsert i π Q) d m=
      ((m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight Q d m := by
  unfold gramOrderedDirtySourceInsert
  rw [gramMinimalColorWeight_reflect,gramOrderedFreshInsert_weight,gramMinimalColorWeight_reflect]

theorem gramOrderedDirtySourceFamily_orientation_weight {n : ℕ} (i : Fin (n+1))
    (Q : GramOrderedDirtyNonloopBase i) (d m : ℕ) :
    (∑π : Equiv.Perm (Fin 2),
      gramMinimalColorWeight ((gramOrderedDirtySourceFamilyEquiv i) (π,Q)).val d m)=
      ((2 : ℝ)*(m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight Q.val d m := by
  simp only [gramOrderedDirtySourceFamilyEquiv_configuration,gramOrderedDirtySourceInsert_weight,
    Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    show Nat.factorial 2=2 from rfl,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `dirty_source_marks` -/

section

/-! # Actual enriched marks of the source-side dirty primitive

The two reflection maps are composed with the actual target-side dirty
subdivision map. Its attachment-dependent port choice is retained. All
maps are determined by the independent lower word and orientation.
-/

namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

noncomputable def gramOrderedDirtySourceAttachmentEquiv {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramOrderedDirtyNonloopBase i) :
    gramIntrinsicCoreAttachments Q.val.1 ≃
      gramIntrinsicCoreAttachments (gramOrderedDirtySourceInsert i π Q.val).1 := by
  let R := gramMinimalConfigurationReflect Q.val
  let F := gramOrderedFreshInsert (Fin.rev i) π R
  have hd : Fin.rev i∈gramIntrinsicDirtyOriginalEdges R.1 :=
    (gramOrderedDirtyBaseReflectionEquiv i Q).property.1
  have hne : ¬R.1.sample.r (Fin.rev i) (nextIndex (Fin.rev i)) :=
    (gramOrderedDirtyBaseReflectionEquiv i Q).property.2
  exact (gramIntrinsicCoreAttachmentReflectionEquiv Q.val.1).symm.trans
    ((gramOrderedDirtyAttachmentEquiv (Fin.rev i) π R hd hne).trans
      (gramIntrinsicCoreAttachmentReflectionEquiv F.1).symm)

noncomputable def gramOrderedDirtySourceTaggedPortEquiv {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramOrderedDirtyNonloopBase i) :
    GramIntrinsicTaggedCorePort Q.val.1 ≃
      GramIntrinsicTaggedCorePort (gramOrderedDirtySourceInsert i π Q.val).1 := by
  let R := gramMinimalConfigurationReflect Q.val
  let F := gramOrderedFreshInsert (Fin.rev i) π R
  have hd : Fin.rev i∈gramIntrinsicDirtyOriginalEdges R.1 :=
    (gramOrderedDirtyBaseReflectionEquiv i Q).property.1
  have hne : ¬R.1.sample.r (Fin.rev i) (nextIndex (Fin.rev i)) :=
    (gramOrderedDirtyBaseReflectionEquiv i Q).property.2
  exact (gramIntrinsicTaggedCorePortReflectionEquiv Q.val.1 Q.val.2.val).symm.trans
    ((gramOrderedDirtyTaggedPortEquiv (Fin.rev i) π R hd hne).trans
      (gramIntrinsicTaggedCorePortReflectionEquiv F.1 F.2.val).symm)

/-- The intermediate reflected original tag is an actual retained tag,
not a separately supplied target address. -/
noncomputable def gramOrderedDirtySourceIntermediateTag {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramOrderedDirtyNonloopBase i)
    (z : GramIntrinsicTaggedCorePort Q.val.1) :
    GramIntrinsicTaggedCorePort
      (gramOrderedFreshInsert (Fin.rev i) π (gramMinimalConfigurationReflect Q.val)).1 :=
  gramOrderedDirtyTaggedPortEquiv (Fin.rev i) π (gramMinimalConfigurationReflect Q.val)
    (gramOrderedDirtyBaseReflectionEquiv i Q).property.1
    (gramOrderedDirtyBaseReflectionEquiv i Q).property.2
    ((gramIntrinsicTaggedCorePortReflectionEquiv Q.val.1 Q.val.2.val).symm z)

/-- The final output reflects the target chart's genuine tagged endpoint.
The first reflected lower tag has the independently proved literal
edge-and-side reflection formula. -/
@[simp] theorem gramOrderedDirtySourceTaggedPortEquiv_original {n : ℕ}
    (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (Q : GramOrderedDirtyNonloopBase i)
    (z : GramIntrinsicTaggedCorePort Q.val.1) :
    gramIntrinsicTaggedCorePort_original (gramOrderedDirtySourceTaggedPortEquiv i π Q z)=
      gramSampleEndpointReflection (n+2)
        (gramIntrinsicTaggedCorePort_original (gramOrderedDirtySourceIntermediateTag i π Q z)) := by
  let R := gramMinimalConfigurationReflect Q.val
  let F := gramOrderedFreshInsert (Fin.rev i) π R
  let y := gramOrderedDirtySourceIntermediateTag i π Q z
  have h := gramIntrinsicTaggedCorePortReflectionEquiv_symm_original F.1 F.2.val y
  change gramIntrinsicTaggedCorePort_original
    ((gramIntrinsicTaggedCorePortReflectionEquiv F.1 F.2.val).symm y)=_
  exact h

theorem gramOrderedDirtySourceTaggedPortEquiv_recover {n : ℕ}
    (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (Q : GramOrderedDirtyNonloopBase i)
    (z : GramIntrinsicTaggedCorePort Q.val.1) :
    (gramOrderedDirtySourceTaggedPortEquiv i π Q).symm
      (gramOrderedDirtySourceTaggedPortEquiv i π Q z)=z :=
  (gramOrderedDirtySourceTaggedPortEquiv i π Q).symm_apply_apply z

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `fresh_mark_transport` -/

section

/-! # Actual enriched marks through the ordered covered fresh chart

The endpoint map is the inverse old cyclic chart, the true fresh endpoint
injection, and the inverse parent cyclic chart. In particular it retains
the incoming-side movement at the split. The core, attachment and tagged
port equivalences are composed from the actual primitive equivalences.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

namespace GramCoreMarkTransport

/-- Inversion is available along a genuine literal endpoint equivalence;
no inverse of an arbitrary embedding is asserted. -/
noncomputable def inverseEquiv {j k : ℕ} {p : GramWickPattern j} {q : GramWickPattern k}
    (E : GramSampleEndpoint j≃GramSampleEndpoint k)
    (T : GramCoreMarkTransport p q E.toEmbedding) :
    GramCoreMarkTransport q p E.symm.toEmbedding where
  core := T.core.symm
  attachments := T.attachments.symm
  tagged := T.tagged.symm
  original z := by
    apply E.injective
    change E (gramIntrinsicTaggedCorePort_original (T.tagged.symm z))=
      E (E.symm (gramIntrinsicTaggedCorePort_original z))
    rw [Equiv.apply_symm_apply]
    have h := T.original (T.tagged.symm z)
    change gramIntrinsicTaggedCorePort_original (T.tagged (T.tagged.symm z))=
      E (gramIntrinsicTaggedCorePort_original (T.tagged.symm z)) at h
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

noncomputable def congrEmbedding {j k : ℕ} {p : GramWickPattern j} {q : GramWickPattern k}
    {f g : GramSampleEndpoint j↪GramSampleEndpoint k} (h : f=g)
    (T : GramCoreMarkTransport p q f) : GramCoreMarkTransport p q g := by
  subst g
  exact T

end GramCoreMarkTransport

/-- A true length cast preserves both original endpoint coordinates. -/
def gramEndpointLengthEquiv {j k : ℕ} (h : j=k) :
    GramSampleEndpoint j≃GramSampleEndpoint k :=
  Equiv.cast (congrArg GramSampleEndpoint h)

noncomputable def gramLengthCoreMarkTransport {j k : ℕ} (h : j=k)
    (Q : GramMinimalConfiguration j) :
    GramCoreMarkTransport Q.1 (gramMinimalConfigurationLengthEquiv h Q).1
      (gramEndpointLengthEquiv h).toEmbedding := by
  cases h
  exact GramCoreMarkTransport.refl Q.1

/-- The actual original endpoint embedding, retaining the incoming-side
movement of the selected split as well as the two cyclic charts. -/
def gramOrderedFreshRetainedEndpoint {n : ℕ} (i : Fin (n+1)) :
    GramSampleEndpoint (n+1)↪GramSampleEndpoint (n+2) :=
  ((gramSampleEndpointCyclicEquiv (finCycle (gramOrderedFreshOldStart i))).symm.toEmbedding).trans
    ((gramFreshOldEndpoint n).trans
      (gramSampleEndpointCyclicEquiv (finCycle (gramOrderedFreshParentStart i)).symm).symm.toEmbedding)

@[simp] theorem gramOrderedFreshRetainedEndpoint_source {n : ℕ} (i j : Fin (n+1)) :
    gramOrderedFreshRetainedEndpoint i (j,0)=(gramOrderedFreshRetainedEdge i j,0) := by
  change (gramSampleEndpointCyclicEquiv (finCycle (gramOrderedFreshParentStart i)).symm).symm
      (gramFreshOldEndpoint n ((finCycle (gramOrderedFreshOldStart i)).symm j,0))=_
  rw [gramFreshOldEndpoint_source]
  rfl

@[simp] theorem gramOrderedFreshRetainedEndpoint_side {n : ℕ} (i : Fin (n+1))
    (x : GramSampleEndpoint (n+1)) :
    (gramOrderedFreshRetainedEndpoint i x).2=x.2 := rfl

/-- A genuinely covered fresh split transports every true enriched tag
through its actual wedge. The whole old word may be marked. -/
noncomputable def gramOrderedFreshCoreMarkTransport_of_covered {n : ℕ}
    (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1))
    (hcovered : i∈gramIntrinsicCoveredEdges Q.1) :
    GramCoreMarkTransport Q.1 (gramOrderedFreshInsert i π Q).1
      (gramOrderedFreshRetainedEndpoint i) := by
  let e := finCycle (gramOrderedFreshOldStart i)
  let f := finCycle (gramOrderedFreshParentStart i)
  let R := gramMinimalConfigurationReindex Q e (finCycle_nextIndex (gramOrderedFreshOldStart i))
  let F := (gramFreshSingletonConfiguration n (π,R)).val
  let hB := exists_gramOrderedFreshRotatedCleanBlock_of_covered i Q hcovered
  let B := Classical.choose hB
  have hBlast := Classical.choose_spec hB
  let T0 := GramCoreMarkTransport.inverseEquiv (gramSampleEndpointCyclicEquiv e)
    (gramCyclicCoreMarkTransport Q.1 Q.2.val e (finCycle_nextIndex (gramOrderedFreshOldStart i)))
  let T1 : GramCoreMarkTransport (gramMinimalPattern R.2.val)
      (gramFreshInsertedPattern R.1 R.2.val π) (gramFreshOldEndpoint n) :=
    { core := gramFreshCleanCoreGraphIso R.1 R.2.val π B hBlast
      attachments := gramFreshCleanCoreAttachmentEquiv R.1 R.2.val π B hBlast
      tagged := gramFreshCleanTaggedCorePortEquiv R.1 R.2.val π B hBlast
      original := gramFreshCleanTaggedCorePortEquiv_original R.1 R.2.val π B hBlast }
  let T2 := GramCoreMarkTransport.inverseEquiv (gramSampleEndpointCyclicEquiv f.symm)
    (gramCyclicCoreMarkTransport F.1 F.2.val f.symm
      (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i))))
  exact T0.trans ((T1.congrSource R.2.property).trans T2)

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `fresh_slot_chart` -/

section

/-! Original-slot chart for the checked cyclic fresh insertion. This
exposes its exact old and new endpoint images, so local closed intervals
can be compared with stationary singleton surgery literally. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open InitialWrapHermite OriginalEstimatesProof
variable {n : ℕ}

 theorem gramSlotReindex_outgoing (e : Equiv.Perm (Fin n)) (i : Fin n) (u : Fin 2) :
    gramSlotReindex e (gramOutgoingSlot i u)=gramOutgoingSlot (e i) u:=by
  fin_cases u <;> rfl

 theorem gramSlotReindex_incoming (e : Equiv.Perm (Fin n)) (i : Fin n) (u : Fin 2) :
    gramSlotReindex e (gramIncomingSlot i u)=gramIncomingSlot (e i) u:=by
  fin_cases u <;> rfl

noncomputable def gramOrderedFreshSlotEquiv (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) :
    GramWickSlot (n+1)⊕GramWickSlot 1≃GramWickSlot (n+2):=
  (Equiv.sumCongr (gramSlotReindex (finCycle (gramOrderedFreshOldStart i))).symm (Equiv.refl _)).trans
    ((gramFreshSlotEquiv n π).trans (gramSlotReindex (finCycle (gramOrderedFreshParentStart i))))

noncomputable def gramOrderedFreshRawInsert (i : Fin (n+1)) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) : GramRawPairing (n+2):=
  gramRawPairingReindex (gramFreshInsert n π
    (gramRawPairingReindex P (finCycle (gramOrderedFreshOldStart i))))
      (finCycle (gramOrderedFreshParentStart i)).symm

 theorem gramOrderedFreshRawInsert_old (i : Fin (n+1)) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (z : GramWickSlot (n+1)) :
    (gramOrderedFreshRawInsert i π P).val (gramOrderedFreshSlotEquiv i π (.inl z))=
      gramOrderedFreshSlotEquiv i π (.inl (P.val z)):=by
  simp only [gramOrderedFreshRawInsert,gramRawPairingReindex_apply,gramSlotReindex_symm,
    Equiv.symm_symm,gramOrderedFreshSlotEquiv,Equiv.trans_apply,Equiv.sumCongr_apply,
    Sum.map_inl,Equiv.symm_apply_apply]
  change gramSlotReindex (finCycle (gramOrderedFreshParentStart i))
    ((gramFreshInsert n π (gramRawPairingReindex P (finCycle (gramOrderedFreshOldStart i)))).val
      (gramFreshOldSlot n π ((gramSlotReindex (finCycle (gramOrderedFreshOldStart i))).symm z)))=_
  rw [gramFreshInsert_old,gramRawPairingReindex_apply,Equiv.apply_symm_apply]
  rfl

 theorem gramOrderedFreshRawInsert_new (i : Fin (n+1)) (π : Equiv.Perm (Fin 2))
    (P : GramRawPairing (n+1)) (z : GramWickSlot 1) :
    (gramOrderedFreshRawInsert i π P).val (gramOrderedFreshSlotEquiv i π (.inr z))=
      gramOrderedFreshSlotEquiv i π (.inr (gramOneLoopRawPairing.val z)):=by
  simp only [gramOrderedFreshRawInsert,gramRawPairingReindex_apply,gramSlotReindex_symm,
    Equiv.symm_symm,gramOrderedFreshSlotEquiv,Equiv.trans_apply,Equiv.sumCongr_apply,
    Sum.map_inr,Equiv.refl_apply,Equiv.symm_apply_apply]
  change gramSlotReindex (finCycle (gramOrderedFreshParentStart i))
    ((gramFreshInsert n π (gramRawPairingReindex P (finCycle (gramOrderedFreshOldStart i)))).val
      (gramFreshNewSlot n π z))=_
  rw [gramFreshInsert_new]
  rfl

 theorem gramOrderedFreshSlotEquiv_old_outgoing (i j : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    gramOrderedFreshSlotEquiv i π (.inl (gramOutgoingSlot j u))=
      gramOutgoingSlot (gramOrderedFreshRetainedEdge i j) u:=by
  change gramSlotReindex (finCycle (gramOrderedFreshParentStart i))
    (gramFreshOldSlot n π ((gramSlotReindex (finCycle (gramOrderedFreshOldStart i))).symm
      (gramOutgoingSlot j u)))=_
  rw [←gramSlotReindex_symm,gramSlotReindex_outgoing,gramFreshOldSlot_outgoing,gramSlotReindex_outgoing]
  rfl

 theorem gramOrderedFreshSlotEquiv_old_incoming_split (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    gramOrderedFreshSlotEquiv i π (.inl (gramIncomingSlot i u))=
      gramIncomingSlot (gramOrderedFreshPosition i) (π u):=by
  change gramSlotReindex (finCycle (gramOrderedFreshParentStart i))
    (gramFreshOldSlot n π ((gramSlotReindex (finCycle (gramOrderedFreshOldStart i))).symm
      (gramIncomingSlot i u)))=_
  rw [←gramSlotReindex_symm,gramSlotReindex_incoming]
  have hi : (finCycle (gramOrderedFreshOldStart i)).symm i=Fin.last n:=by
    apply (finCycle (gramOrderedFreshOldStart i)).injective
    rw [Equiv.apply_symm_apply,gramOrderedFreshOldStart_last]
  rw [hi,gramFreshOldSlot_incoming_last,gramSlotReindex_incoming,gramOrderedFreshParentStart_last]

 theorem gramOrderedFreshSlotEquiv_old_incoming_other (i j : Fin (n+1)) (hji : j≠i)
    (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    gramOrderedFreshSlotEquiv i π (.inl (gramIncomingSlot j u))=
      gramIncomingSlot (gramOrderedFreshRetainedEdge i j) u:=by
  change gramSlotReindex (finCycle (gramOrderedFreshParentStart i))
    (gramFreshOldSlot n π ((gramSlotReindex (finCycle (gramOrderedFreshOldStart i))).symm
      (gramIncomingSlot j u)))=_
  rw [←gramSlotReindex_symm,gramSlotReindex_incoming]
  have hj : (finCycle (gramOrderedFreshOldStart i)).symm j≠Fin.last n:=by
    intro h
    apply hji
    have hh:=congrArg (finCycle (gramOrderedFreshOldStart i)) h
    rw [Equiv.apply_symm_apply,gramOrderedFreshOldStart_last] at hh
    exact hh
  rw [gramFreshOldSlot_incoming_other n π _ hj,gramSlotReindex_incoming]
  rfl

 theorem gramOrderedFreshSlotEquiv_new_outgoing (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    gramOrderedFreshSlotEquiv i π (.inr (gramOutgoingSlot 0 u))=
      gramOutgoingSlot (gramOrderedFreshPosition i) (π u):=by
  change gramSlotReindex (finCycle (gramOrderedFreshParentStart i))
    (gramFreshNewSlot n π (gramOutgoingSlot 0 u))=_
  rw [gramFreshNewSlot_outgoing,gramSlotReindex_outgoing,gramOrderedFreshParentStart_last]

 theorem gramOrderedFreshSlotEquiv_new_incoming (i : Fin (n+1)) (π : Equiv.Perm (Fin 2)) (u : Fin 2) :
    gramOrderedFreshSlotEquiv i π (.inr (gramIncomingSlot 0 u))=
      gramIncomingSlot (gramOrderedFreshRetainedEdge i i) u:=by
  change gramSlotReindex (finCycle (gramOrderedFreshParentStart i))
    (gramFreshNewSlot n π (gramIncomingSlot 0 u))=_
  rw [gramFreshNewSlot_incoming,gramSlotReindex_incoming]
  congr 2
  have hi : (finCycle (gramOrderedFreshOldStart i)).symm i=Fin.last n:=by
    apply (finCycle (gramOrderedFreshOldStart i)).injective
    rw [Equiv.apply_symm_apply,gramOrderedFreshOldStart_last]
  simp only [hi]

 theorem gramOrderedFreshRawInsert_configuration (i : Fin (n+1)) (π : Equiv.Perm (Fin 2))
    (Q : GramMinimalConfiguration (n+1)) :
    gramOrderedFreshRawInsert i π (gramMinimalConfigurationRaw Q)=
      gramMinimalConfigurationRaw (gramOrderedFreshInsert i π Q):=rfl
end EllipsoidFitting.Graph.CompressedLiftGram

end
