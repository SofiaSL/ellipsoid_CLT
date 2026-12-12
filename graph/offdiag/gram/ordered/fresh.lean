import graph.offdiag.gram.ordered.leading
import graph.offdiag.gram.fresh.core_source_ports
import graph.offdiag.gram.cyclic.permutation_uniqueness
import graph.offdiag.gram.pure.core

/-!
# Fresh

This module collects the following parts, each in its own section:

- `fresh_insertion`: Original-root-preserving insertion immediately after a chosen edge
- `fresh_core_transport`: The ordered fresh decoder preserves the true attachment-free core
- `fresh_family`: Exact ordered original singleton family at every nonzero position
-/

/-! ## `fresh_insertion` -/

section

/-! # Original-root-preserving insertion immediately after a chosen edge

The split is the actual colored fresh-sample insertion, conjugated by
its two explicit chronological charts. Old prefix positions, including
root zero, stay fixed. The fresh outgoing edge is placed at i+1.
Orientation and the full old generated minimum are recovered jointly.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 def gramOrderedFreshOldStart {n : ℕ} (i : Fin (n+1)) : Fin (n+1) :=
  ⟨if i.val=n then 0 else i.val+1,by have hi:=i.isLt;split_ifs <;> omega⟩

 def gramOrderedFreshParentStart {n : ℕ} (i : Fin (n+1)) : Fin (n+2) :=
  ⟨if i.val=n then 0 else i.val+2,by have hi:=i.isLt;split_ifs <;> omega⟩

 def gramOrderedFreshPosition {n : ℕ} (i : Fin (n+1)) : Fin (n+2) :=
  ⟨i.val+1,by have hi:=i.isLt;omega⟩

 def gramOrderedFreshRetainedEdge {n : ℕ} (i : Fin (n+1)) (j : Fin (n+1)) : Fin (n+2) :=
  finCycle (gramOrderedFreshParentStart i)
    (((finCycle (gramOrderedFreshOldStart i)).symm j).castSucc)

 theorem gramOrderedFreshRetainedEdge_val {n : ℕ} (i j : Fin (n+1)) :
    (gramOrderedFreshRetainedEdge i j).val = if j.val ≤ i.val then j.val else j.val+1 := by
  unfold gramOrderedFreshRetainedEdge
  change (((finCycle (gramOrderedFreshOldStart i)).symm j).val+
    (gramOrderedFreshParentStart i).val)%(n+2) = _
  rw [gramFinCycle_symm_val]
  simp only [gramOrderedFreshOldStart,gramOrderedFreshParentStart]
  have hi:=i.isLt
  have hj:=j.isLt
  by_cases hz : i.val=n
  · have hji : ¬j.val<0 := by omega
    simp only [ite_eq_left hz,ite_eq_right hji,Nat.sub_zero,Nat.add_zero]
    rw [Nat.mod_eq_of_lt (show j.val< n+2 by omega),ite_eq_left (show j.val≤ i.val by omega)]
  · simp only [ite_eq_right hz]
    by_cases hji : j.val< i.val+1
    · rw [ite_eq_left hji,ite_eq_left (show j.val≤ i.val by omega)]
      have hs : (n+1-(i.val+1)+j.val)+(i.val+2)=(n+2)+j.val := by omega
      simp only [hs,Nat.add_mod,Nat.mod_self,Nat.zero_add,
        Nat.mod_eq_of_lt (show j.val< n+2 by omega)]
    · rw [ite_eq_right hji,ite_eq_right (show ¬j.val≤ i.val by omega)]
      have hs : (j.val-(i.val+1))+(i.val+2)=j.val+1 := by omega
      rw [hs,Nat.mod_eq_of_lt (show j.val+1< n+2 by omega)]

 theorem gramOrderedFreshRetainedEdge_prefix {n : ℕ} (i j : Fin (n+1)) (hj : j ≤ i) :
    (gramOrderedFreshRetainedEdge i j).val=j.val := by
  change j.val ≤ i.val at hj
  rw [gramOrderedFreshRetainedEdge_val,ite_eq_left hj]

 theorem gramOrderedFreshRetainedEdge_root {n : ℕ} (i : Fin (n+1)) :
    (gramOrderedFreshRetainedEdge i (0 : Fin (n+1))).val=0 := by
  rw [gramOrderedFreshRetainedEdge_val]
  simp

 theorem gramOrderedFreshParentStart_last {n : ℕ} (i : Fin (n+1)) :
    finCycle (gramOrderedFreshParentStart i) (Fin.last (n+1))=gramOrderedFreshPosition i := by
  apply Fin.ext
  change ((n+1)+(if i.val=n then 0 else i.val+2))%(n+2)=i.val+1
  have hi:=i.isLt
  by_cases hz : i.val=n
  · simp only [ite_eq_left hz,Nat.add_zero,Nat.mod_eq_of_lt (show n+1< n+2 by omega)]
    omega
  · simp only [ite_eq_right hz]
    have hs : n+1+(i.val+2)=(n+2)+(i.val+1) := by omega
    simp only [hs,Nat.add_mod,Nat.mod_self,Nat.zero_add,
      Nat.mod_eq_of_lt (show i.val+1< n+2 by omega)]

 noncomputable def gramOrderedFreshInsert {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1)) :
    GramMinimalConfiguration (n+2) :=
  let R := gramMinimalConfigurationReindex Q (finCycle (gramOrderedFreshOldStart i))
    (finCycle_nextIndex (gramOrderedFreshOldStart i))
  gramMinimalConfigurationReindex (gramFreshSingletonConfiguration n (π,R)).val
    (finCycle (gramOrderedFreshParentStart i)).symm
    (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i)))

 @[simp] theorem gramOrderedFreshInsert_raw {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1)) :
    gramMinimalConfigurationRaw (gramOrderedFreshInsert i π Q) =
      gramRawPairingReindex
        (gramFreshInsert n π (gramRawPairingReindex (gramMinimalConfigurationRaw Q)
          (finCycle (gramOrderedFreshOldStart i))))
        (finCycle (gramOrderedFreshParentStart i)).symm := rfl

 theorem gramOrderedFreshInsert_deficit {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1)) :
    gramDimensionDeficit (gramOrderedFreshInsert i π Q).1=gramDimensionDeficit Q.1 := by
  change gramDimensionDeficit ((gramFreshSingletonConfiguration n
    (π,gramMinimalConfigurationReindex Q (finCycle (gramOrderedFreshOldStart i))
      (finCycle_nextIndex (gramOrderedFreshOldStart i)))).val.1.cyclicReindex _) = _
  rw [gramDimensionDeficit_cyclicReindex,gramFreshSingletonConfiguration_deficit]
  exact gramDimensionDeficit_cyclicReindex Q.1 _

 theorem gramOrderedFreshInsert_weight {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1)) (d m : ℕ) :
    gramMinimalColorWeight (gramOrderedFreshInsert i π Q) d m =
      ((m : ℝ)*(d : ℝ)⁻¹^2)*gramMinimalColorWeight Q d m := by
  unfold gramOrderedFreshInsert
  rw [gramMinimalColorWeight_reindex,gramMinimalColorWeight_eq_generated,
    gramFreshSingletonConfiguration_raw,gramFreshGeneratedColorWeight]
  have he := gramMinimalColorWeight_reindex Q (finCycle (gramOrderedFreshOldStart i))
    (finCycle_nextIndex (gramOrderedFreshOldStart i)) d m
  rw [gramMinimalColorWeight_eq_generated] at he
  rw [he]

 theorem gramOrderedFreshInsert_injective {n : ℕ} (i : Fin (n+1)) :
    Function.Injective (fun Z : Equiv.Perm (Fin 2) × GramMinimalConfiguration (n+1) =>
      gramOrderedFreshInsert i Z.1 Z.2) := by
  intro Z U h
  have he := (gramMinimalConfigurationCyclicEquiv
    (finCycle (gramOrderedFreshParentStart i)).symm
      (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i)))).injective h
  have hf := gramFreshSingletonConfiguration_injective n (Subtype.ext he)
  have hfirst := congrArg (fun T : Equiv.Perm (Fin 2) × GramMinimalConfiguration (n+1) => T.1) hf
  have hsecond := congrArg (fun T : Equiv.Perm (Fin 2) × GramMinimalConfiguration (n+1) => T.2) hf
  apply Prod.ext
  · exact hfirst
  · exact (gramMinimalConfigurationCyclicEquiv (finCycle (gramOrderedFreshOldStart i))
      (finCycle_nextIndex (gramOrderedFreshOldStart i))).injective hsecond

end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `fresh_core_transport` -/

section

/-! # The ordered fresh decoder preserves the true attachment-free core

Every original edge of an actual attachment-free generated word is
covered by a genuine clean block. The fresh operation therefore uses its
actual clean wedge, and both explicit cyclic charts preserve the entire
original source-port image and empty enriched attachment set.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramIntrinsicCoreSourcePorts_cyclic_eq_inverse_image {k : ℕ}
    (p : GramWickPattern k) (W : GramPatternPairing p)
    (e : Equiv.Perm (Fin k)) (he : ∀j,e (nextIndex j)=nextIndex (e j)) :
    gramIntrinsicCoreSourcePorts (p.cyclicReindex e) =
      (gramIntrinsicCoreSourcePorts p).image (e).symm := by
  ext j
  rw [gramIntrinsicCoreSourcePorts_cyclic_mem p W e he j]
  constructor
  · intro hj
    exact Finset.mem_image.mpr ⟨e j,hj,(e).symm_apply_apply j⟩
  · intro hj
    obtain ⟨x,hx,hxj⟩ := Finset.mem_image.mp hj
    have hjx : e j=x := by rw [←hxj,Equiv.apply_symm_apply]
    exact hjx.symm ▸ hx

 theorem gramOrderedFreshRetainedEdge_injective {n : ℕ} (i : Fin (n+1)) :
    Function.Injective (gramOrderedFreshRetainedEdge i) := by
  intro x y h
  apply (finCycle (gramOrderedFreshOldStart i)).symm.injective
  exact Fin.castSucc_injective _ ((finCycle (gramOrderedFreshParentStart i)).injective h)

section
variable {n : ℕ} (i : Fin (n+1)) (π : Equiv.Perm (Fin 2))
variable (Q : GramMinimalConfiguration (n+1)) (hA : gramIntrinsicCoreAttachments Q.1=∅)
include hA
local notation "e" => finCycle (gramOrderedFreshOldStart i)
local notation "f" => finCycle (gramOrderedFreshParentStart i)
local notation "R" => gramMinimalConfigurationReindex Q e (finCycle_nextIndex (gramOrderedFreshOldStart i))
local notation "F" => gramFreshSingletonConfiguration n (π,R)

 theorem gramOrderedFreshRotated_attachment_empty : gramIntrinsicCoreAttachments (R).1=∅ := by
  have hc := Nat.card_congr (gramIntrinsicCoreAttachmentCyclicEquiv Q.1 e
    (finCycle_nextIndex (gramOrderedFreshOldStart i)))
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe] at hc
  apply Finset.card_eq_zero.mp
  change (gramIntrinsicCoreAttachments (Q.1.cyclicReindex e)).card=0
  rw [hc,hA,Finset.card_empty]

 theorem exists_gramOrderedFreshRotatedCleanBlock :
    ∃ B : GramIntrinsicCleanBlocks (gramMinimalPattern (R).2.val),
      Fin.last n∈gramIntrinsicCleanBlockEdges (gramMinimalPattern (R).2.val) B := by
  have hcover : gramIntrinsicCoveredEdges (gramMinimalPattern (R).2.val)=Finset.univ := by
    rw [(R).2.property]
    exact gramPureCore_covered_edges_eq_univ (R).1 (R).2.val
      (congrArg GramWickPattern.coordinate (R).2.property) (by omega)
      (gramOrderedFreshRotated_attachment_empty i Q hA)
  have he : Fin.last n∈gramIntrinsicCoveredEdges (gramMinimalPattern (R).2.val) := by
    rw [hcover];exact Finset.mem_univ _
  obtain ⟨B,_,hB⟩ := Finset.mem_biUnion.mp he
  exact ⟨B,hB⟩

 theorem gramOrderedFreshInsert_source_image :
    gramIntrinsicCoreSourcePorts (gramOrderedFreshInsert i π Q).1 =
      (gramIntrinsicCoreSourcePorts Q.1).image (gramOrderedFreshRetainedEdge i) := by
  obtain ⟨B,hB⟩ := exists_gramOrderedFreshRotatedCleanBlock i Q hA
  have hF := gramFreshCleanCoreSourcePorts_eq_image (R).1 (R).2.val π B hB
  rw [(R).2.property] at hF
  change gramIntrinsicCoreSourcePorts (F).val.1 =
    (gramIntrinsicCoreSourcePorts (R).1).image Fin.castSucc at hF
  change gramIntrinsicCoreSourcePorts ((F).val.1.cyclicReindex (f).symm)=_
  rw [gramIntrinsicCoreSourcePorts_cyclic_eq_inverse_image (F).val.1 (F).val.2.val (f).symm
    (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i))),hF]
  change ((gramIntrinsicCoreSourcePorts (Q.1.cyclicReindex e)).image Fin.castSucc).image f = _
  rw [gramIntrinsicCoreSourcePorts_cyclic_eq_inverse_image Q.1 Q.2.val e
    (finCycle_nextIndex (gramOrderedFreshOldStart i)),Finset.image_image,Finset.image_image]
  rfl

 theorem gramOrderedFreshInsert_source_mem (j : Fin (n+1)) :
    gramOrderedFreshRetainedEdge i j∈gramIntrinsicCoreSourcePorts (gramOrderedFreshInsert i π Q).1 ↔
      j∈gramIntrinsicCoreSourcePorts Q.1 := by
  rw [gramOrderedFreshInsert_source_image i π Q hA]
  constructor
  · intro hj
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hj
    have hxj := gramOrderedFreshRetainedEdge_injective i he
    exact hxj ▸ hx
  · intro hj
    exact Finset.mem_image.mpr ⟨j,hj,rfl⟩

 theorem gramOrderedFreshInsert_source_card :
    (gramIntrinsicCoreSourcePorts (gramOrderedFreshInsert i π Q).1).card =
      (gramIntrinsicCoreSourcePorts Q.1).card := by
  rw [gramOrderedFreshInsert_source_image i π Q hA]
  exact Finset.card_image_of_injective _ (gramOrderedFreshRetainedEdge_injective i)

 theorem gramOrderedFreshInsert_root_mem :
    (0 : Fin (n+2))∈gramIntrinsicCoreSourcePorts (gramOrderedFreshInsert i π Q).1 ↔
      (0 : Fin (n+1))∈gramIntrinsicCoreSourcePorts Q.1 := by
  have he : gramOrderedFreshRetainedEdge i (0 : Fin (n+1))=(0 : Fin (n+2)) :=
    Fin.ext (gramOrderedFreshRetainedEdge_root i)
  rw [←he]
  exact gramOrderedFreshInsert_source_mem i π Q hA _

 theorem gramOrderedFreshInsert_attachment_empty :
    gramIntrinsicCoreAttachments (gramOrderedFreshInsert i π Q).1=∅ := by
  obtain ⟨B,hB⟩ := exists_gramOrderedFreshRotatedCleanBlock i Q hA
  have hF := Nat.card_congr (gramFreshCleanCoreAttachmentEquiv (R).1 (R).2.val π B hB)
  rw [(R).2.property] at hF
  have hp := Nat.card_congr (gramIntrinsicCoreAttachmentCyclicEquiv (F).val.1 (f).symm
    (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshParentStart i))))
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe] at hF hp
  change (gramIntrinsicCoreAttachments (R).1).card =
    (gramIntrinsicCoreAttachments (F).val.1).card at hF
  apply Finset.card_eq_zero.mp
  change (gramIntrinsicCoreAttachments ((F).val.1.cyclicReindex (f).symm)).card=0
  rw [hp,←hF,gramOrderedFreshRotated_attachment_empty i Q hA,Finset.card_empty]

end
end EllipsoidFitting.Graph.CompressedLiftGram

end

/-! ## `fresh_family` -/

section

/-! # Exact ordered original singleton family at every nonzero position

The genuine actual singleton condition determines the retained orientation
and the original-root-preserving old generated minimum. Both original raw
roundtrips are proved by the checked last-singleton family and its two
explicit cyclic charts. No old clean status or graph inverse is assumed.
-/

open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram
open OriginalEstimatesProof

 theorem gramOrderedFreshInsert_singleton {n : ℕ} (i : Fin (n+1))
    (π : Equiv.Perm (Fin 2)) (Q : GramMinimalConfiguration (n+1)) :
    ∀j,(gramOrderedFreshInsert i π Q).1.sample.r (gramOrderedFreshPosition i) j →
      j=gramOrderedFreshPosition i := by
  let e := finCycle (gramOrderedFreshOldStart i)
  let f := finCycle (gramOrderedFreshParentStart i)
  let R := gramMinimalConfigurationReindex Q e (finCycle_nextIndex (gramOrderedFreshOldStart i))
  let F := gramFreshSingletonConfiguration n (π,R)
  intro j hj
  change F.val.1.sample.r (f.symm (gramOrderedFreshPosition i)) (f.symm j) at hj
  have hpos : f.symm (gramOrderedFreshPosition i)=Fin.last (n+1) := by
    apply f.injective
    rw [Equiv.apply_symm_apply]
    exact (gramOrderedFreshParentStart_last i).symm
  rw [hpos] at hj
  have he := F.property (f.symm j) hj
  calc
    j=f (f.symm j) := (f.apply_symm_apply j).symm
    _=f (Fin.last (n+1)) := congrArg f he
    _=gramOrderedFreshPosition i := gramOrderedFreshParentStart_last i

 abbrev GramOrderedSingletonConfigurations {n : ℕ} (i : Fin (n+1)) :=
  {A : GramMinimalConfiguration (n+2) //
    ∀j,A.1.sample.r (gramOrderedFreshPosition i) j → j=gramOrderedFreshPosition i}

 noncomputable def gramOrderedFreshSingletonConfiguration {n : ℕ} (i : Fin (n+1))
    (Z : Equiv.Perm (Fin 2) × GramMinimalConfiguration (n+1)) :
    GramOrderedSingletonConfigurations i :=
  ⟨gramOrderedFreshInsert i Z.1 Z.2,gramOrderedFreshInsert_singleton i Z.1 Z.2⟩

 theorem gramOrderedFreshSingletonConfiguration_injective {n : ℕ} (i : Fin (n+1)) :
    Function.Injective (gramOrderedFreshSingletonConfiguration i) := by
  intro Z U h
  exact gramOrderedFreshInsert_injective i (congrArg Subtype.val h)

 theorem gramOrderedFreshSingletonConfiguration_surjective {n : ℕ} (i : Fin (n+1)) :
    Function.Surjective (gramOrderedFreshSingletonConfiguration i) := by
  intro Z
  let e := finCycle (gramOrderedFreshOldStart i)
  let f := finCycle (gramOrderedFreshParentStart i)
  let A := gramMinimalConfigurationReindex Z.val f
    (finCycle_nextIndex (gramOrderedFreshParentStart i))
  have hs : ∀j,A.1.sample.r (Fin.last (n+1)) j → j=Fin.last (n+1) := by
    intro j hj
    change Z.val.1.sample.r (f (Fin.last (n+1))) (f j) at hj
    rw [gramOrderedFreshParentStart_last] at hj
    have he := Z.property (f j) hj
    apply f.injective
    rw [gramOrderedFreshParentStart_last]
    exact he
  let V : GramLastSingletonConfigurations n := ⟨A,hs⟩
  obtain ⟨X,hX⟩ := gramFreshSingletonConfiguration_surjective n V
  let Q := gramMinimalConfigurationReindex X.2 e.symm
    (gramReindex_symm_next _ (finCycle_nextIndex (gramOrderedFreshOldStart i)))
  refine ⟨(X.1,Q),?_⟩
  apply Subtype.ext
  apply gramMinimalConfigurationRaw_injective
  have hraw := congrArg (fun B : GramLastSingletonConfigurations n => gramMinimalConfigurationRaw B.val) hX
  change gramFreshInsert n X.1 (gramMinimalConfigurationRaw X.2)=
    gramRawPairingReindex (gramMinimalConfigurationRaw Z.val) f at hraw
  change gramRawPairingReindex
    (gramFreshInsert n X.1 (gramRawPairingReindex
      (gramRawPairingReindex (gramMinimalConfigurationRaw X.2) e.symm) e)) f.symm = _
  rw [show gramRawPairingReindex
      (gramRawPairingReindex (gramMinimalConfigurationRaw X.2) e.symm) e =
      gramMinimalConfigurationRaw X.2 from gramRawPairingReindex_symm _ e.symm,
    hraw,gramRawPairingReindex_symm]

 noncomputable def gramOrderedFreshSingletonFamilyEquiv {n : ℕ} (i : Fin (n+1)) :
    Equiv.Perm (Fin 2) × GramMinimalConfiguration (n+1) ≃ GramOrderedSingletonConfigurations i :=
  Equiv.ofBijective (gramOrderedFreshSingletonConfiguration i)
    ⟨gramOrderedFreshSingletonConfiguration_injective i,gramOrderedFreshSingletonConfiguration_surjective i⟩

 theorem gramOrderedFreshSingletonFamily_rebuild {n : ℕ} (i : Fin (n+1))
    (Z : GramOrderedSingletonConfigurations i) :
    gramOrderedFreshInsert i ((gramOrderedFreshSingletonFamilyEquiv i).symm Z).1
      ((gramOrderedFreshSingletonFamilyEquiv i).symm Z).2 = Z.val :=
  congrArg Subtype.val ((gramOrderedFreshSingletonFamilyEquiv i).apply_symm_apply Z)

end EllipsoidFitting.Graph.CompressedLiftGram

end
