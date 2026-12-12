import graph.offdiag.schur.clean.strand_distinct
import graph.finite.involution

/-!
# Run units

This module collects the following parts, each in its own section:

- `strand_extremal`: Canonical last and penultimate ORIGINAL cells of an actual maximal strand. The last cell has no enabled forward continuation; positive excess length supplies the genuine guarded penultimate-to-last st
- `run_labels`: All oriented finite labels of the actual maximal paired strands. The carrier, pair count and involution are read from original mates. Every commuting label is retained, with its exact common multiplic
- `run_units`: Actual component sizes and the genuine excess-cell units carried by each oriented run label. The measure counts original clean edges, not a supplied stream length.
-/

/-! ## `strand_extremal` -/

section

/-! Canonical last and penultimate ORIGINAL cells of an actual maximal
strand. The last cell has no enabled forward continuation; positive
excess length supplies the genuine guarded penultimate-to-last step. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
variable {I : Type} [Fintype I]
section Extremal
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)

noncomputable def cleanGramStrandLast (a : CleanGramEdge τ l s P) : CleanGramStrandComponent τ l s P a:=
  (cleanGramStrandIntervalEquiv τ l s P a).symm
    ⟨cleanGramStrandLength τ l s P a-1,by have h:=cleanGramStrandLength_pos τ l s P a;omega⟩

theorem cleanGramStrandLast_position (a : CleanGramEdge τ l s P) :
    (cleanGramStrandLast τ l s P a).val.val.2.val=
      cleanGramStrandFirstPosition τ l s P a+(cleanGramStrandLength τ l s P a-1):=
  cleanGramStrandIntervalEquiv_symm_position τ l s P a _

theorem cleanGramStrand_position_le_last (a : CleanGramEdge τ l s P)
    (z : CleanGramStrandComponent τ l s P a) : z.val.val.2.val≤(cleanGramStrandLast τ l s P a).val.val.2.val := by
  have hz:=cleanGramStrandIntervalEquiv_symm_position τ l s P a
    (cleanGramStrandIntervalEquiv τ l s P a z)
  rw [Equiv.symm_apply_apply] at hz
  have hj:=(cleanGramStrandIntervalEquiv τ l s P a z).isLt
  have hl:=cleanGramStrandLast_position τ l s P a
  omega

/-- This is the exact terminal condition; the guard itself need not fail. -/
theorem cleanGramStrandLast_no_enabled_forward (a b : CleanGramEdge τ l s P)
    (hG : CleanGramGoodEnd τ l s P ((cleanGramStrandLast τ l s P a).val,1)) :
    gramChronologicalNeighbor l (cleanGramStrandLast τ l s P a).val.val 1≠some b.val := by
  intro hn
  have hs : CleanGramStrandStep τ l s P (cleanGramStrandLast τ l s P a).val b:=Or.inl ⟨1,hG,hn⟩
  let w : CleanGramStrandComponent τ l s P a:=⟨b,Relation.EqvGen.trans _ _ _
    (cleanGramStrandLast τ l s P a).property (Relation.EqvGen.rel _ _ hs)⟩
  have hb:=cleanGramStrand_position_le_last τ l s P a w
  have he:=(gramChronologicalNeighbor_spec l (cleanGramStrandLast τ l s P a).val.val b.val 1 hn).2
  change b.val.2.val≤(cleanGramStrandLast τ l s P a).val.val.2.val at hb
  have hi : b.val.2.val=(cleanGramStrandLast τ l s P a).val.val.2.val+1:=by simpa only [show (1 : Fin 2)≠0 by decide,ite_false] using he
  omega

theorem cleanGramStrandLast_mate_no_enabled (a b : CleanGramEdge τ l s P)
    (hG : CleanGramGoodEnd τ l s P
      (cleanGramEdgeMate τ l s P (cleanGramStrandLast τ l s P a).val,
        (cleanGramCellData τ l s P (cleanGramStrandLast τ l s P a).val).2 1)) :
    gramChronologicalNeighbor l (cleanGramEdgeMate τ l s P (cleanGramStrandLast τ l s P a).val).val
      ((cleanGramCellData τ l s P (cleanGramStrandLast τ l s P a).val).2 1)≠some b.val := by
  intro hn
  let x:=(cleanGramStrandLast τ l s P a).val
  have hc:=clean_cell_neighbor_partners τ l s P (cleanGramEdgeMate τ l s P x) b
    ((cleanGramCellData τ l s P x).2 1) hn hG.1 hG.2.1
  have hgood : CleanGramGoodEnd τ l s P (x,1):=
    (cleanGramGoodEnd_mate_iff τ l s P (x,1)).mp hG
  apply cleanGramStrandLast_no_enabled_forward τ l s P a (cleanGramEdgeMate τ l s P b) hgood
  have h:=hc.1
  rw [cleanGramEdgeMate_involutive,(cleanGramCellData_reverse τ l s P x).2,Equiv.symm_apply_apply] at h
  exact h

noncomputable def cleanGramStrandPenultimate (a : CleanGramEdge τ l s P)
    (hl : 1< cleanGramStrandLength τ l s P a) : CleanGramStrandComponent τ l s P a:=
  (cleanGramStrandIntervalEquiv τ l s P a).symm ⟨cleanGramStrandLength τ l s P a-2,by omega⟩

theorem cleanGramStrandPenultimate_position (a : CleanGramEdge τ l s P)
    (hl : 1< cleanGramStrandLength τ l s P a) :
    (cleanGramStrandPenultimate τ l s P a hl).val.val.2.val=
      cleanGramStrandFirstPosition τ l s P a+(cleanGramStrandLength τ l s P a-2):=
  cleanGramStrandIntervalEquiv_symm_position τ l s P a _

theorem cleanGramStrandPenultimate_last_step (a : CleanGramEdge τ l s P)
    (hl : 1< cleanGramStrandLength τ l s P a) :
    CleanGramGoodEnd τ l s P ((cleanGramStrandPenultimate τ l s P a hl).val,1) ∧
      gramChronologicalNeighbor l (cleanGramStrandPenultimate τ l s P a hl).val.val 1=
        some (cleanGramStrandLast τ l s P a).val.val := by
  apply cleanGramStrandStep_forward τ l s P
  · exact cleanGramStrandIntervalEquiv_symm_step τ l s P a
      ⟨cleanGramStrandLength τ l s P a-2,by omega⟩
      ⟨cleanGramStrandLength τ l s P a-1,by omega⟩ (by change (cleanGramStrandLength τ l s P a-2)+1=cleanGramStrandLength τ l s P a-1;omega)
  · have hp:=cleanGramStrandPenultimate_position τ l s P a hl
    have hlast:=cleanGramStrandLast_position τ l s P a
    omega
theorem cleanGramStrandComponent_ne_mate (a : CleanGramEdge τ l s P)
    (x y : CleanGramStrandComponent τ l s P a) : x.val≠cleanGramEdgeMate τ l s P y.val := by
  intro he
  have hr : Relation.EqvGen (CleanGramStrandStep τ l s P) y.val x.val:=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ y.property) x.property
  rw [he] at hr
  exact cleanGramStrand_not_related_mate τ l s P y.val hr

theorem cleanGramStrandPenultimate_not_last_pair (a : CleanGramEdge τ l s P)
    (hl : 1< cleanGramStrandLength τ l s P a) :
    (cleanGramStrandPenultimate τ l s P a hl).val≠(cleanGramStrandLast τ l s P a).val ∧
    (cleanGramStrandPenultimate τ l s P a hl).val≠cleanGramEdgeMate τ l s P (cleanGramStrandLast τ l s P a).val ∧
    cleanGramEdgeMate τ l s P (cleanGramStrandPenultimate τ l s P a hl).val≠(cleanGramStrandLast τ l s P a).val ∧
    cleanGramEdgeMate τ l s P (cleanGramStrandPenultimate τ l s P a hl).val≠
      cleanGramEdgeMate τ l s P (cleanGramStrandLast τ l s P a).val := by
  have hstep:=cleanGramStrandPenultimate_last_step τ l s P a hl
  have hne : (cleanGramStrandPenultimate τ l s P a hl).val≠(cleanGramStrandLast τ l s P a).val:=by
    intro he
    exact gramChronologicalNeighbor_ne l (cleanGramStrandPenultimate τ l s P a hl).val.val
      (cleanGramStrandLast τ l s P a).val.val 1 hstep.2 (congrArg Subtype.val he).symm
  exact ⟨hne,cleanGramStrandComponent_ne_mate τ l s P a _ _,
    (cleanGramStrandComponent_ne_mate τ l s P a
      (cleanGramStrandLast τ l s P a) (cleanGramStrandPenultimate τ l s P a hl)).symm,
    fun he=>hne ((cleanGramEdgeMate_involutive τ l s P).injective he)⟩

end Extremal
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `run_labels` -/

section

/-! All oriented finite labels of the actual maximal paired strands.
The carrier, pair count and involution are read from original mates.
Every commuting label is retained, with its exact common multiplicity. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
variable {I : Type} [Fintype I]
section Labels
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
abbrev CleanGramStrandClass:=Quotient (cleanGramStrandSetoid τ l s P)
noncomputable local instance : Fintype (CleanGramEdge τ l s P):=Fintype.ofFinite _
noncomputable local instance : Fintype (CleanGramStrandClass τ l s P):=Fintype.ofFinite _

noncomputable def cleanGramRunCount : ℕ:=
  FinitePairedInvolution.indexedPairCount (cleanGramStrandMate τ l s P)
    (FinitePairedInvolution.finiteRank (V:=CleanGramStrandClass τ l s P))

abbrev CleanGramRunLabels (N : ℕ):=
  FinitePairedInvolution.InvolutionTag (cleanGramStrandMate τ l s P) (Fin N)

noncomputable def cleanGramCanonicalRunLabels : CleanGramRunLabels τ l s P (cleanGramRunCount τ l s P):=
  ⟨FinitePairedInvolution.indexedPairSplit (cleanGramStrandMate τ l s P)
      (FinitePairedInvolution.finiteRank (V:=CleanGramStrandClass τ l s P))
      (cleanGramStrandMate_involutive τ l s P) (cleanGramStrandMate_ne τ l s P),
    fun x=>FinitePairedInvolution.indexedPairSplit_mate (cleanGramStrandMate τ l s P)
      (FinitePairedInvolution.finiteRank (V:=CleanGramStrandClass τ l s P))
      (cleanGramStrandMate_involutive τ l s P) (cleanGramStrandMate_ne τ l s P) x⟩

theorem cleanGramRunLabels_card : Nat.card (CleanGramRunLabels τ l s P (cleanGramRunCount τ l s P))=
    2^(cleanGramRunCount τ l s P)*(cleanGramRunCount τ l s P).factorial :=
  FinitePairedInvolution.indexedInvolutionTag_card (cleanGramStrandMate τ l s P)
    (FinitePairedInvolution.finiteRank (V:=CleanGramStrandClass τ l s P))
    (cleanGramStrandMate_involutive τ l s P) (cleanGramStrandMate_ne τ l s P)

theorem cleanGramStrandClass_card : Nat.card (CleanGramStrandClass τ l s P)=2*cleanGramRunCount τ l s P := by
  calc
    Nat.card (CleanGramStrandClass τ l s P)=
        Nat.card (Fin (cleanGramRunCount τ l s P)×Fin 2):=
      Nat.card_congr (cleanGramCanonicalRunLabels τ l s P).val
    _=2*cleanGramRunCount τ l s P:=by simp [Nat.mul_comm]

noncomputable def cleanGramLabeledStrand {N : ℕ} (E : CleanGramRunLabels τ l s P N)
    (i : Fin N) (t : Fin 2) : CleanGramStrandClass τ l s P:=E.val.symm (i,t)

theorem cleanGramLabeledStrand_mate {N : ℕ} (E : CleanGramRunLabels τ l s P N)
    (i : Fin N) (t : Fin 2) :
    cleanGramStrandMate τ l s P (cleanGramLabeledStrand τ l s P E i t)=
      cleanGramLabeledStrand τ l s P E i t.rev := by
  apply E.val.injective
  change E.val (cleanGramStrandMate τ l s P (E.val.symm (i,t)))=E.val (E.val.symm (i,t.rev))
  rw [E.property,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

noncomputable def cleanGramStrandCopy : CleanGramStrandClass τ l s P→ I:=
  Quotient.lift (fun a : CleanGramEdge τ l s P=>a.val.1)
    (fun _ _ h=>cleanGramStrand_related_copy τ l s P h)

noncomputable def cleanGramRunSource {N : ℕ} (E : CleanGramRunLabels τ l s P N) (i : Fin N) : I:=
  cleanGramStrandCopy τ l s P (cleanGramLabeledStrand τ l s P E i 0)
noncomputable def cleanGramRunTarget {N : ℕ} (E : CleanGramRunLabels τ l s P N) (i : Fin N) : I:=
  cleanGramStrandCopy τ l s P (cleanGramLabeledStrand τ l s P E i 1)
end Labels
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end

/-! ## `run_units` -/

section

/-! Actual component sizes and the genuine excess-cell units carried
by each oriented run label. The measure counts original clean edges,
not a supplied stream length. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical
variable {I : Type} [Fintype I]
section Length
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (P : RawPairing τ l s)
noncomputable local instance : Fintype (CleanGramEdge τ l s P):=Fintype.ofFinite _

abbrev CleanGramStrandClassFiber (q : CleanGramStrandClass τ l s P):=
  {a : CleanGramEdge τ l s P // Quotient.mk (cleanGramStrandSetoid τ l s P) a=q}
noncomputable def cleanGramStrandClassLength (q : CleanGramStrandClass τ l s P) : ℕ:=
  Nat.card (CleanGramStrandClassFiber τ l s P q)

noncomputable def cleanGramStrandClassFiberEquiv (a : CleanGramEdge τ l s P) :
    CleanGramStrandClassFiber τ l s P (Quotient.mk _ a)≃CleanGramStrandComponent τ l s P a where
  toFun z:=⟨z.val,Relation.EqvGen.symm _ _ (Quotient.exact z.property)⟩
  invFun z:=⟨z.val,Quotient.sound (Relation.EqvGen.symm _ _ z.property)⟩
  left_inv _z:=Subtype.ext rfl
  right_inv _z:=Subtype.ext rfl

theorem cleanGramStrandClassLength_mk (a : CleanGramEdge τ l s P) :
    cleanGramStrandClassLength τ l s P (Quotient.mk _ a)=cleanGramStrandLength τ l s P a := by
  unfold cleanGramStrandClassLength
  rw [Nat.card_congr (cleanGramStrandClassFiberEquiv τ l s P a),cleanGramStrandComponent_card]

theorem cleanGramStrandClassLength_pos (q : CleanGramStrandClass τ l s P) :
    0< cleanGramStrandClassLength τ l s P q := by
  refine Quotient.inductionOn q ?_
  intro a
  rw [cleanGramStrandClassLength_mk]
  exact cleanGramStrandLength_pos τ l s P a

noncomputable def cleanGramStrandClassFiberMateEquiv (q : CleanGramStrandClass τ l s P) :
    CleanGramStrandClassFiber τ l s P q≃
      CleanGramStrandClassFiber τ l s P (cleanGramStrandMate τ l s P q) where
  toFun z:=⟨cleanGramEdgeMate τ l s P z.val,congrArg (cleanGramStrandMate τ l s P) z.property⟩
  invFun z:=⟨cleanGramEdgeMate τ l s P z.val,by
    have h:=congrArg (cleanGramStrandMate τ l s P) z.property
    change Quotient.mk _ (cleanGramEdgeMate τ l s P z.val)=
      cleanGramStrandMate τ l s P (cleanGramStrandMate τ l s P q) at h
    rw [cleanGramStrandMate_involutive] at h
    exact h⟩
  left_inv z:=Subtype.ext (cleanGramEdgeMate_involutive τ l s P z.val)
  right_inv z:=Subtype.ext (cleanGramEdgeMate_involutive τ l s P z.val)

theorem cleanGramStrandClassLength_mate (q : CleanGramStrandClass τ l s P) :
    cleanGramStrandClassLength τ l s P (cleanGramStrandMate τ l s P q)=
      cleanGramStrandClassLength τ l s P q :=
  (Nat.card_congr (cleanGramStrandClassFiberMateEquiv τ l s P q)).symm

noncomputable def cleanGramRunUnits {N : ℕ} (E : CleanGramRunLabels τ l s P N) (i : Fin N) : ℕ:=
  cleanGramStrandClassLength τ l s P (cleanGramLabeledStrand τ l s P E i 0)-1

theorem cleanGramRunUnits_base {N : ℕ} (E : CleanGramRunLabels τ l s P N) (i : Fin N) :
    cleanGramStrandClassLength τ l s P (cleanGramLabeledStrand τ l s P E i 0)=
      cleanGramRunUnits τ l s P E i+1 := by
  have h:=cleanGramStrandClassLength_pos τ l s P (cleanGramLabeledStrand τ l s P E i 0)
  unfold cleanGramRunUnits
  omega
end Length
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical

end
