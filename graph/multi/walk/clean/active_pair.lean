import graph.multi.walk.clean.stopped_last
import graph.finite.involution

/-!
# Active pair

This module collects the following parts, each in its own section:

- `penultimate_related`: The actual penultimate address is intrinsic to the generated strand, just as the actual last address is.
- `run_labels`: All oriented finite labels of the actual maximal paired strands. The carrier, pair count and involution are read from original mates. Every commuting label is retained, with its exact common multiplic
- `run_units`: Actual component sizes and the genuine excess-cell units carried by each oriented run label. The measure counts original clean edges, not a supplied stream length.
- `active_pair`: The active address is computed from an ALL-labeled actual strand. Its primary endpoint is the last original cell, its receiver is the actual mate, and positive units expose the genuine penultimate sha
-/

/-! ## `penultimate_related` -/

section

/-! The actual penultimate address is intrinsic to the generated
strand, just as the actual last address is. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor_spec)
variable {F R I : Type} [Fintype R] [Fintype I]

theorem cleanStrandPenultimate_eq_of_related
    (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
    (a b : CleanEdge r l P) (hab : (cleanStrandSetoid r α l P).r a b)
    (ha : 1< cleanStrandLength r α l P a) (hb : 1< cleanStrandLength r α l P b) :
    (cleanStrandPenultimate r α l P a ha).val=
      (cleanStrandPenultimate r α l P b hb).val:=by
  let y : CleanStrandComponent r α l P a:=
    ⟨(cleanStrandPenultimate r α l P b hb).val,
      (cleanStrandSetoid r α l P).trans hab (cleanStrandPenultimate r α l P b hb).property⟩
  have hlast:=cleanStrandLast_eq_of_related r α l P a b hab
  have hna:=(cleanStrandPenultimate_last_step r α l P a ha).2
  have hnb:=(cleanStrandPenultimate_last_step r α l P b hb).2
  have hpa:=(gramChronologicalNeighbor_spec l
    (cleanStrandPenultimate r α l P a ha).val.val
    (cleanStrandLast r α l P a).val.val 1 hna).2
  have hpb:=(gramChronologicalNeighbor_spec l
    (cleanStrandPenultimate r α l P b hb).val.val
    (cleanStrandLast r α l P b).val.val 1 hnb).2
  have hpos : cleanStrandPosition r l P (cleanStrandPenultimate r α l P a ha).val=
      cleanStrandPosition r l P y.val:=by
    simp only [show (1 : Fin 2)≠0 by decide,ite_false] at hpa hpb
    have hlastpos:=congrArg (fun c : CleanEdge r l P=>c.val.2.val) hlast
    change (cleanStrandPenultimate r α l P a ha).val.val.2.val=
      (cleanStrandPenultimate r α l P b hb).val.val.2.val
    omega
  exact congrArg Subtype.val (cleanStrandPosition_component_injective r α l P a hpos)
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `run_labels` -/

section

/-! All oriented finite labels of the actual maximal paired strands.
The carrier, pair count and involution are read from original mates.
Every commuting label is retained, with its exact common multiplicity. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
section Labels
variable (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (P : RawPairing r l)
abbrev CleanStrandClass:=Quotient (cleanStrandSetoid r α l P)
noncomputable local instance : Fintype (CleanEdge r l P):=Fintype.ofFinite _
noncomputable local instance : Fintype (CleanStrandClass r α l P):=Fintype.ofFinite _

noncomputable def cleanRunCount : ℕ:=
  FinitePairedInvolution.indexedPairCount (cleanStrandMate r α l P)
    (FinitePairedInvolution.finiteRank (V:=CleanStrandClass r α l P))

abbrev CleanRunLabels (N : ℕ):=
  FinitePairedInvolution.InvolutionTag (cleanStrandMate r α l P) (Fin N)

noncomputable def cleanCanonicalRunLabels : CleanRunLabels r α l P (cleanRunCount r α l P):=
  ⟨FinitePairedInvolution.indexedPairSplit (cleanStrandMate r α l P)
      (FinitePairedInvolution.finiteRank (V:=CleanStrandClass r α l P))
      (cleanStrandMate_involutive r α l P) (cleanStrandMate_ne r α l P),
    fun x=>FinitePairedInvolution.indexedPairSplit_mate (cleanStrandMate r α l P)
      (FinitePairedInvolution.finiteRank (V:=CleanStrandClass r α l P))
      (cleanStrandMate_involutive r α l P) (cleanStrandMate_ne r α l P) x⟩

theorem cleanRunLabels_card : Nat.card (CleanRunLabels r α l P (cleanRunCount r α l P))=
    2^(cleanRunCount r α l P)*(cleanRunCount r α l P).factorial :=
  FinitePairedInvolution.indexedInvolutionTag_card (cleanStrandMate r α l P)
    (FinitePairedInvolution.finiteRank (V:=CleanStrandClass r α l P))
    (cleanStrandMate_involutive r α l P) (cleanStrandMate_ne r α l P)

theorem cleanStrandClass_card : Nat.card (CleanStrandClass r α l P)=2*cleanRunCount r α l P := by
  calc
    Nat.card (CleanStrandClass r α l P)=
        Nat.card (Fin (cleanRunCount r α l P)×Fin 2):=
      Nat.card_congr (cleanCanonicalRunLabels r α l P).val
    _=2*cleanRunCount r α l P:=by simp [Nat.mul_comm]

noncomputable def cleanLabeledStrand {N : ℕ} (E : CleanRunLabels r α l P N)
    (i : Fin N) (t : Fin 2) : CleanStrandClass r α l P:=E.val.symm (i,t)

theorem cleanLabeledStrand_mate {N : ℕ} (E : CleanRunLabels r α l P N)
    (i : Fin N) (t : Fin 2) :
    cleanStrandMate r α l P (cleanLabeledStrand r α l P E i t)=
      cleanLabeledStrand r α l P E i t.rev := by
  apply E.val.injective
  change E.val (cleanStrandMate r α l P (E.val.symm (i,t)))=E.val (E.val.symm (i,t.rev))
  rw [E.property,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

noncomputable def cleanStrandCopy : CleanStrandClass r α l P→ I:=
  Quotient.lift (fun a : CleanEdge r l P=>a.val.1)
    (fun _ _ h=>cleanStrand_related_copy r α l P h)

noncomputable def cleanRunSource {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N) : I:=
  cleanStrandCopy r α l P (cleanLabeledStrand r α l P E i 0)
noncomputable def cleanRunTarget {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N) : I:=
  cleanStrandCopy r α l P (cleanLabeledStrand r α l P E i 1)
end Labels
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `run_units` -/

section

/-! Actual component sizes and the genuine excess-cell units carried
by each oriented run label. The measure counts original clean edges,
not a supplied stream length. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
section Length
variable (r : F → ℕ) (α : F → Attachment R I) (l : I → ℕ) (P : RawPairing r l)
noncomputable local instance : Fintype (CleanEdge r l P):=Fintype.ofFinite _

abbrev CleanStrandClassFiber (q : CleanStrandClass r α l P):=
  {a : CleanEdge r l P // Quotient.mk (cleanStrandSetoid r α l P) a=q}
noncomputable def cleanStrandClassLength (q : CleanStrandClass r α l P) : ℕ:=
  Nat.card (CleanStrandClassFiber r α l P q)

noncomputable def cleanStrandClassFiberEquiv (a : CleanEdge r l P) :
    CleanStrandClassFiber r α l P (Quotient.mk _ a)≃CleanStrandComponent r α l P a where
  toFun z:=⟨z.val,Relation.EqvGen.symm _ _ (Quotient.exact z.property)⟩
  invFun z:=⟨z.val,Quotient.sound (Relation.EqvGen.symm _ _ z.property)⟩
  left_inv _z:=Subtype.ext rfl
  right_inv _z:=Subtype.ext rfl

theorem cleanStrandClassLength_mk (a : CleanEdge r l P) :
    cleanStrandClassLength r α l P (Quotient.mk _ a)=cleanStrandLength r α l P a := by
  unfold cleanStrandClassLength
  rw [Nat.card_congr (cleanStrandClassFiberEquiv r α l P a),cleanStrandComponent_card]

theorem cleanStrandClassLength_pos (q : CleanStrandClass r α l P) :
    0< cleanStrandClassLength r α l P q := by
  refine Quotient.inductionOn q ?_
  intro a
  rw [cleanStrandClassLength_mk]
  exact cleanStrandLength_pos r α l P a

noncomputable def cleanStrandClassFiberMateEquiv (q : CleanStrandClass r α l P) :
    CleanStrandClassFiber r α l P q≃
      CleanStrandClassFiber r α l P (cleanStrandMate r α l P q) where
  toFun z:=⟨cleanMate r l P z.val,congrArg (cleanStrandMate r α l P) z.property⟩
  invFun z:=⟨cleanMate r l P z.val,by
    have h:=congrArg (cleanStrandMate r α l P) z.property
    change Quotient.mk _ (cleanMate r l P z.val)=
      cleanStrandMate r α l P (cleanStrandMate r α l P q) at h
    rw [cleanStrandMate_involutive] at h
    exact h⟩
  left_inv z:=Subtype.ext (cleanMate_involutive r l P z.val)
  right_inv z:=Subtype.ext (cleanMate_involutive r l P z.val)

theorem cleanStrandClassLength_mate (q : CleanStrandClass r α l P) :
    cleanStrandClassLength r α l P (cleanStrandMate r α l P q)=
      cleanStrandClassLength r α l P q :=
  (Nat.card_congr (cleanStrandClassFiberMateEquiv r α l P q)).symm

noncomputable def cleanRunUnits {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N) : ℕ:=
  cleanStrandClassLength r α l P (cleanLabeledStrand r α l P E i 0)-1

theorem cleanRunUnits_base {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N) :
    cleanStrandClassLength r α l P (cleanLabeledStrand r α l P E i 0)=
      cleanRunUnits r α l P E i+1 := by
  have h:=cleanStrandClassLength_pos r α l P (cleanLabeledStrand r α l P E i 0)
  unfold cleanRunUnits
  omega
end Length
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `active_pair` -/

section

/-! The active address is computed from an ALL-labeled actual strand.
Its primary endpoint is the last original cell, its receiver is the actual
mate, and positive units expose the genuine penultimate shared row. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
variable {F R I : Type} [Fintype R] [Fintype I]
section Active
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
variable {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N)

noncomputable def cleanLabeledRepresentative (t : Fin 2) : CleanEdge r l P:=
  Quotient.out (cleanLabeledStrand r α l P E i t)

theorem cleanLabeledRepresentative_class (t : Fin 2) :
    Quotient.mk (cleanStrandSetoid r α l P) (cleanLabeledRepresentative r α l P E i t)=
      cleanLabeledStrand r α l P E i t:=
  Quotient.out_eq _

noncomputable def cleanActiveLast : CleanEdge r l P:=
  (cleanStrandLast r α l P (cleanLabeledRepresentative r α l P E i 0)).val

noncomputable def cleanActiveMate : CleanEdge r l P:=
  cleanMate r l P (cleanActiveLast r α l P E i)

theorem cleanActiveLast_class :
    Quotient.mk (cleanStrandSetoid r α l P) (cleanActiveLast r α l P E i)=
      cleanLabeledStrand r α l P E i 0:=by
  apply Eq.trans _ (cleanLabeledRepresentative_class r α l P E i 0)
  exact Quotient.sound ((cleanStrandSetoid r α l P).symm
    (cleanStrandLast r α l P (cleanLabeledRepresentative r α l P E i 0)).property)

theorem cleanActiveMate_class :
    Quotient.mk (cleanStrandSetoid r α l P) (cleanActiveMate r α l P E i)=
      cleanLabeledStrand r α l P E i 1:=by
  have h:=congrArg (cleanStrandMate r α l P) (cleanActiveLast_class r α l P E i)
  rw [cleanLabeledStrand_mate] at h
  exact h

theorem cleanActiveLast_label :
    E.val (Quotient.mk (cleanStrandSetoid r α l P) (cleanActiveLast r α l P E i))=(i,0):=by
  rw [cleanActiveLast_class]
  exact E.val.apply_symm_apply _

theorem cleanActiveMate_label :
    E.val (Quotient.mk (cleanStrandSetoid r α l P) (cleanActiveMate r α l P E i))=(i,1):=by
  rw [cleanActiveMate_class]
  exact E.val.apply_symm_apply _

noncomputable def cleanActiveAnchor (j : Fin 2) : CleanEdge r l P:=
  if j=0 then cleanActiveLast r α l P E i else cleanActiveMate r α l P E i

noncomputable def cleanActiveSide (j : Fin 2) : Fin 2:=
  if j=0 then 1 else (cleanCellData r l P (cleanActiveLast r α l P E i)).2 1

theorem cleanActiveAnchor_mate (j : Fin 2) :
    cleanMate r l P (cleanActiveAnchor r α l P E i j)=
      cleanActiveAnchor r α l P E i j.rev:=by
  fin_cases j
  · change cleanMate r l P (cleanActiveLast r α l P E i)=cleanActiveMate r α l P E i
    rfl
  · change cleanMate r l P (cleanMate r l P (cleanActiveLast r α l P E i))=
      cleanActiveLast r α l P E i
    exact cleanMate_involutive r l P _

theorem cleanActiveAnchor_class (j : Fin 2) :
    Quotient.mk (cleanStrandSetoid r α l P) (cleanActiveAnchor r α l P E i j)=
      cleanLabeledStrand r α l P E i j:=by
  fin_cases j
  · exact cleanActiveLast_class r α l P E i
  · exact cleanActiveMate_class r α l P E i

theorem cleanActiveAnchor_no_enabled (j : Fin 2) (b : CleanEdge r l P)
    (hG : CleanGoodEnd r α l P
      (cleanActiveAnchor r α l P E i j,cleanActiveSide r α l P E i j)) :
    gramChronologicalNeighbor l (cleanActiveAnchor r α l P E i j).val
      (cleanActiveSide r α l P E i j)≠some b.val:=by
  fin_cases j
  · exact cleanStrandLast_no_enabled_forward r α l P
      (cleanLabeledRepresentative r α l P E i 0) b hG
  · exact cleanStrandLast_mate_no_enabled r α l P
      (cleanLabeledRepresentative r α l P E i 0) b hG

theorem cleanActiveLength_gt_one (hu : 0< cleanRunUnits r α l P E i) :
    1< cleanStrandLength r α l P (cleanLabeledRepresentative r α l P E i 0):=by
  have h:=cleanRunUnits_base r α l P E i
  rw [←cleanLabeledRepresentative_class r α l P E i 0,
    cleanStrandClassLength_mk] at h
  omega

noncomputable def cleanActivePenultimate (hu : 0< cleanRunUnits r α l P E i) :
    CleanEdge r l P:=
  (cleanStrandPenultimate r α l P (cleanLabeledRepresentative r α l P E i 0)
    (cleanActiveLength_gt_one r α l P E i hu)).val

theorem cleanActivePenultimate_class (hu : 0< cleanRunUnits r α l P E i) :
    Quotient.mk (cleanStrandSetoid r α l P) (cleanActivePenultimate r α l P E i hu)=
      cleanLabeledStrand r α l P E i 0:=by
  apply Eq.trans _ (cleanLabeledRepresentative_class r α l P E i 0)
  exact Quotient.sound ((cleanStrandSetoid r α l P).symm
    (cleanStrandPenultimate r α l P (cleanLabeledRepresentative r α l P E i 0)
      (cleanActiveLength_gt_one r α l P E i hu)).property)

theorem cleanActivePenultimate_step (hu : 0< cleanRunUnits r α l P E i) :
    CleanGoodEnd r α l P (cleanActivePenultimate r α l P E i hu,1) ∧
      gramChronologicalNeighbor l (cleanActivePenultimate r α l P E i hu).val 1=
        some (cleanActiveLast r α l P E i).val:=
  cleanStrandPenultimate_last_step r α l P (cleanLabeledRepresentative r α l P E i 0)
    (cleanActiveLength_gt_one r α l P E i hu)

theorem cleanActiveLast_inner_good (hu : 0< cleanRunUnits r α l P E i) :
    CleanGoodEnd r α l P (cleanActiveLast r α l P E i,0):=by
  have h:=cleanActivePenultimate_step r α l P E i hu
  exact cleanGoodEnd_neighbor r α l P 1 h.2 h.1

theorem cleanActivePenultimate_not_last_pair (hu : 0< cleanRunUnits r α l P E i) :
    cleanActivePenultimate r α l P E i hu≠cleanActiveLast r α l P E i ∧
    cleanActivePenultimate r α l P E i hu≠cleanActiveMate r α l P E i ∧
    cleanMate r l P (cleanActivePenultimate r α l P E i hu)≠cleanActiveLast r α l P E i ∧
    cleanMate r l P (cleanActivePenultimate r α l P E i hu)≠cleanActiveMate r α l P E i:=
  cleanStrandPenultimate_not_last_pair r α l P
    (cleanLabeledRepresentative r α l P E i 0) (cleanActiveLength_gt_one r α l P E i hu)

/-- No representative address is stored in the labeled state. -/
theorem cleanActiveLast_eq_last (a : CleanEdge r l P)
    (ha : Quotient.mk (cleanStrandSetoid r α l P) a=cleanLabeledStrand r α l P E i 0) :
    cleanActiveLast r α l P E i=(cleanStrandLast r α l P a).val:=by
  apply cleanStrandLast_eq_of_related r α l P
  exact Quotient.exact ((cleanLabeledRepresentative_class r α l P E i 0).trans ha.symm)
end Active
end EllipsoidFitting.Graph.MultiWalkSource

end
