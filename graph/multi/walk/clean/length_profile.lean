import graph.multi.walk.two.walk_clean_erasure
import graph.multi.walk.clean.active_pair
import graph.finite.paired

/-!
# Length profile

This module collects the following parts, each in its own section:

- `distinct_erasure`: Canonical distinct-copy restriction. The labeled primary last cell computes both copies, both removed original edge indices, the endpoint permutation and the port letter. No address or old word is sup
- `labeled_length_cast`: Literal dependent length transport for the labeled raw unit state. Every function below transports actual data along a proved equality; no source/row/kernel equivalence is supplied as reconstruction d
- `length_profile`: The original copy lengths are the genuine dirty-cell base plus the incidences of all actual paired strands and their excess-cell units. Every oriented run label is retained; a same-copy pair contribut
-/

/-! ## `distinct_erasure` -/

section

/-! Canonical distinct-copy restriction. The labeled primary last cell
computes both copies, both removed original edge indices, the endpoint
permutation and the port letter. No address or old word is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical.TwoWalk (setLengths setLengths_left setLengths_right setLengths_restore)
variable {F R I : Type} [Fintype R] [Fintype I]

noncomputable def rawLengthCast (r : F→ℕ) {l k : I→ℕ} (h : l=k) : RawPairing r l≃RawPairing r k:=by
  cases h
  exact Equiv.refl _
noncomputable def edgeLengthCast {l k : I→ℕ} (h : l=k) : Edge l≃Edge k:=
  Equiv.sigmaCongr (Equiv.refl I) (fun b=>finCongr (congrFun h b))
noncomputable def cleanEdgeLengthCast (r : F→ℕ) {l k : I→ℕ} (h : l=k) (P : RawPairing r l) :
    CleanEdge r l P≃CleanEdge r k (rawLengthCast r h P):=
  Equiv.subtypeEquiv (edgeLengthCast h) (by cases h;intro a;rfl)

omit [Fintype I] in
theorem cleanEdgeLengthCast_val (r : F→ℕ) {l k : I→ℕ} (h : l=k) (P : RawPairing r l)
    (a : CleanEdge r l P) : (cleanEdgeLengthCast r h P a).val=edgeLengthCast h a.val:=rfl

omit [Fintype I] in
theorem cleanEdgeLengthCast_mate (r : F→ℕ) {l k : I→ℕ} (h : l=k) (P : RawPairing r l)
    (a : CleanEdge r l P) :
    cleanMate r k (rawLengthCast r h P) (cleanEdgeLengthCast r h P a)=
      cleanEdgeLengthCast r h P (cleanMate r l P a):=by
  cases h
  rfl

omit [Fintype I] in
theorem cleanEdgeLengthCast_data (r : F→ℕ) {l k : I→ℕ} (h : l=k) (P : RawPairing r l)
    (a : CleanEdge r l P) :
    cleanCellData r k (rawLengthCast r h P) (cleanEdgeLengthCast r h P a)=cleanCellData r l P a:=by
  cases h
  rfl

omit [Fintype I] in
theorem rawLengthCast_inverse (r : F→ℕ) {l k : I→ℕ} (h : l=k) (P : RawPairing r k) :
    rawLengthCast r h (rawLengthCast r h.symm P)=P:=by
  cases h
  rfl

section Cut
variable (r : F→ℕ) (l : I→ℕ) (P : RawPairing r l) (a : CleanEdge r l P)
noncomputable def cleanCutSource : I:=a.val.1
noncomputable def cleanCutTarget : I:=(cleanMate r l P a).val.1
noncomputable def cleanCutSourceLength : ℕ:=l (cleanCutSource r l P a)-1
noncomputable def cleanCutTargetLength : ℕ:=l (cleanCutTarget r l P a)-1

omit [Fintype I] in
theorem cleanCutSourceLength_eq : cleanCutSourceLength r l P a+1=l (cleanCutSource r l P a):=by
  have h:=a.val.2.isLt
  change a.val.2.val< l (cleanCutSource r l P a) at h
  unfold cleanCutSourceLength
  omega

omit [Fintype I] in
theorem cleanCutTargetLength_eq : cleanCutTargetLength r l P a+1=l (cleanCutTarget r l P a):=by
  have h:=(cleanMate r l P a).val.2.isLt
  change (cleanMate r l P a).val.2.val< l (cleanCutTarget r l P a) at h
  unfold cleanCutTargetLength
  omega

noncomputable def cleanCutUpperLength : I→ℕ:=
  setLengths l (cleanCutSource r l P a) (cleanCutTarget r l P a)
    (cleanCutSourceLength r l P a+1) (cleanCutTargetLength r l P a+1)
noncomputable def cleanCutLowerLength : I→ℕ:=
  setLengths l (cleanCutSource r l P a) (cleanCutTarget r l P a)
    (cleanCutSourceLength r l P a) (cleanCutTargetLength r l P a)

omit [Fintype I] in
theorem cleanCutUpperLength_eq : cleanCutUpperLength r l P a=l:=by
  unfold cleanCutUpperLength
  rw [cleanCutSourceLength_eq,cleanCutTargetLength_eq,setLengths_restore]

noncomputable def cleanCutNormalizedRaw : RawPairing r (cleanCutUpperLength r l P a):=
  rawLengthCast r (cleanCutUpperLength_eq r l P a).symm P
noncomputable def cleanCutNormalizedCell : CleanEdge r (cleanCutUpperLength r l P a)
    (cleanCutNormalizedRaw r l P a):=
  cleanEdgeLengthCast r (cleanCutUpperLength_eq r l P a).symm P a
noncomputable def cleanCutSourcePivot : Fin (cleanCutSourceLength r l P a+1):=
  Fin.cast (cleanCutSourceLength_eq r l P a).symm a.val.2
noncomputable def cleanCutTargetPivot : Fin (cleanCutTargetLength r l P a+1):=
  Fin.cast (cleanCutTargetLength_eq r l P a).symm (cleanMate r l P a).val.2

variable (hne : cleanCutSource r l P a≠cleanCutTarget r l P a)
include hne

omit [Fintype I] in
theorem cleanCutNormalizedCell_left :
    (cleanCutNormalizedCell r l P a).val=
      (⟨cleanCutSource r l P a,Fin.cast
        (setLengths_left l (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
          (cleanCutSourceLength r l P a+1) (cleanCutTargetLength r l P a+1)).symm
        (cleanCutSourcePivot r l P a)⟩ : Edge (cleanCutUpperLength r l P a)):=by
  change edgeLengthCast (cleanCutUpperLength_eq r l P a).symm a.val=_
  exact congrArg (Sigma.mk (cleanCutSource r l P a)) (Fin.ext rfl)

theorem cleanCutNormalizedCell_right :
    (cleanMate r (cleanCutUpperLength r l P a) (cleanCutNormalizedRaw r l P a)
      (cleanCutNormalizedCell r l P a)).val=
      (⟨cleanCutTarget r l P a,Fin.cast
        (setLengths_right l (cleanCutSource r l P a) (cleanCutTarget r l P a)
          (cleanCutSourceLength r l P a+1) (cleanCutTargetLength r l P a+1)).symm
        (cleanCutTargetPivot r l P a)⟩ : Edge (cleanCutUpperLength r l P a)):=by
  have hm : (cleanMate r (cleanCutUpperLength r l P a) (cleanCutNormalizedRaw r l P a)
      (cleanCutNormalizedCell r l P a)).val=
      edgeLengthCast (cleanCutUpperLength_eq r l P a).symm (cleanMate r l P a).val:=
    congrArg Subtype.val (cleanEdgeLengthCast_mate r (cleanCutUpperLength_eq r l P a).symm P a)
  exact hm.trans (congrArg (Sigma.mk (cleanCutTarget r l P a)) (Fin.ext rfl))

noncomputable def cleanDistinctErasedRaw : RawPairing r (cleanCutLowerLength r l P a):=
  TwoWalk.cleanCellErasedRaw r l (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
    (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a)
    (cleanCutNormalizedRaw r l P a) (cleanCutNormalizedCell r l P a)
    (cleanCutNormalizedCell_left r l P a hne) (cleanCutNormalizedCell_right r l P a hne)

theorem cleanDistinctErasedRaw_rebuild :
    rawLengthCast r (cleanCutUpperLength_eq r l P a)
      (TwoWalk.rawInsert r l (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
        (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a)
        (TwoWalk.primarySide (cleanCellData r l P a).2) (cleanCellData r l P a).1
        (cleanDistinctErasedRaw r l P a hne))=P:=by
  have h:=TwoWalk.cleanCellErasedRaw_rebuild r l
    (cleanCutSource r l P a) (cleanCutTarget r l P a) hne
    (cleanCutSourcePivot r l P a) (cleanCutTargetPivot r l P a)
    (cleanCutNormalizedRaw r l P a) (cleanCutNormalizedCell r l P a)
    (cleanCutNormalizedCell_left r l P a hne) (cleanCutNormalizedCell_right r l P a hne)
  have hd:=cleanEdgeLengthCast_data r (cleanCutUpperLength_eq r l P a).symm P a
  change cleanCellData r
    (setLengths l (cleanCutSource r l P a) (cleanCutTarget r l P a)
      (cleanCutSourceLength r l P a+1) (cleanCutTargetLength r l P a+1))
    (cleanCutNormalizedRaw r l P a) (cleanCutNormalizedCell r l P a)=cleanCellData r l P a at hd
  rw [hd] at h
  exact (congrArg (rawLengthCast r (cleanCutUpperLength_eq r l P a)) h).trans
    (rawLengthCast_inverse r (cleanCutUpperLength_eq r l P a) P)
end Cut

section Active
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
variable {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N)
noncomputable def cleanActiveDistinctErasedRaw (_hu : 0< cleanRunUnits r α l P E i)
    (hne : cleanCutSource r l P (cleanActiveLast r α l P E i)≠
      cleanCutTarget r l P (cleanActiveLast r α l P E i)) :
    RawPairing r (cleanCutLowerLength r l P (cleanActiveLast r α l P E i)):=
  cleanDistinctErasedRaw r l P (cleanActiveLast r α l P E i) hne

theorem cleanActiveDistinctErasedRaw_rebuild (hu : 0< cleanRunUnits r α l P E i)
    (hne : cleanCutSource r l P (cleanActiveLast r α l P E i)≠
      cleanCutTarget r l P (cleanActiveLast r α l P E i)) :
    rawLengthCast r (cleanCutUpperLength_eq r l P (cleanActiveLast r α l P E i))
      (TwoWalk.rawInsert r l
        (cleanCutSource r l P (cleanActiveLast r α l P E i))
        (cleanCutTarget r l P (cleanActiveLast r α l P E i)) hne
        (cleanCutSourcePivot r l P (cleanActiveLast r α l P E i))
        (cleanCutTargetPivot r l P (cleanActiveLast r α l P E i))
        (TwoWalk.primarySide (cleanCellData r l P (cleanActiveLast r α l P E i)).2)
        (cleanCellData r l P (cleanActiveLast r α l P E i)).1
        (cleanActiveDistinctErasedRaw r α l P E i hu hne))=P:=
  cleanDistinctErasedRaw_rebuild r l P (cleanActiveLast r α l P E i) hne
end Active
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `labeled_length_cast` -/

section

/-! Literal dependent length transport for the labeled raw unit state.
Every function below transports actual data along a proved equality; no
source/row/kernel equivalence is supplied as reconstruction data. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]

noncomputable def NoSingletonRows (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (P : RawPairing r l) : Prop:=
  ∀a : Row R I l,∃b : Row R I l,b≠a ∧(rowSetoid r α l P).r b a

noncomputable def cleanStrandClassLengthCastEquiv (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing r l) :
    CleanStrandClass r α l P≃CleanStrandClass r α k (rawLengthCast r h P):=by
  cases h
  exact Equiv.refl _

@[simp] theorem cleanStrandClassLengthCast_mk (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing r l) (a : CleanEdge r l P) :
    cleanStrandClassLengthCastEquiv r α h P (Quotient.mk _ a)=
      Quotient.mk _ (cleanEdgeLengthCast r h P a):=by
  cases h
  rfl

@[simp] theorem cleanStrandClassLengthCast_mate (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing r l) (q : CleanStrandClass r α l P) :
    cleanStrandClassLengthCastEquiv r α h P (cleanStrandMate r α l P q)=
      cleanStrandMate r α k (rawLengthCast r h P) (cleanStrandClassLengthCastEquiv r α h P q):=by
  cases h
  rfl

noncomputable def cleanRunLabelsLengthCastEquiv (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing r l) (N : ℕ) :
    CleanRunLabels r α l P N≃CleanRunLabels r α k (rawLengthCast r h P) N:=by
  cases h
  exact Equiv.refl _

@[simp] theorem cleanRunLabelsLengthCast_apply (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing r l) {N : ℕ}
    (E : CleanRunLabels r α l P N) (q : CleanStrandClass r α l P) :
    (cleanRunLabelsLengthCastEquiv r α h P N E).val
      (cleanStrandClassLengthCastEquiv r α h P q)=E.val q:=by
  cases h
  rfl

omit [Fintype R] [Fintype I] in
@[simp] theorem noSingletonRows_lengthCast_iff (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing r l) :
    NoSingletonRows r α k (rawLengthCast r h P)↔NoSingletonRows r α l P:=by
  cases h
  rfl

@[simp] theorem cleanRunUnits_lengthCast (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing r l) {N : ℕ}
    (E : CleanRunLabels r α l P N) (i : Fin N) :
    cleanRunUnits r α k (rawLengthCast r h P) (cleanRunLabelsLengthCastEquiv r α h P N E) i=
      cleanRunUnits r α l P E i:=by
  cases h
  rfl

@[simp] theorem cleanActiveLast_lengthCast (r : F→ℕ) (α : F→ Attachment R I)
    {l k : I→ℕ} (h : l=k) (P : RawPairing r l) {N : ℕ}
    (E : CleanRunLabels r α l P N) (i : Fin N) :
    cleanActiveLast r α k (rawLengthCast r h P) (cleanRunLabelsLengthCastEquiv r α h P N E) i=
      cleanEdgeLengthCast r h P (cleanActiveLast r α l P E i):=by
  cases h
  rfl
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `length_profile` -/

section

/-! The original copy lengths are the genuine dirty-cell base plus the
incidences of all actual paired strands and their excess-cell units.
Every oriented run label is retained; a same-copy pair contributes twice
to that copy. This is an exact actual affine mode identity. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource
open FiniteUniformAverage
variable {F R I : Type} [Fintype R] [Fintype I]
section Profile
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
abbrev DirtyEdge:={a : Edge l //¬∃b,CleanPartner r l P a b}
noncomputable local instance : Fintype (CleanEdge r l P):=Fintype.ofFinite _
noncomputable local instance : Fintype (DirtyEdge r l P):=Fintype.ofFinite _
noncomputable local instance : Fintype (CleanStrandClass r α l P):=Fintype.ofFinite _
noncomputable local instance (q : CleanStrandClass r α l P) :
    Fintype (CleanStrandClassFiber r α l P q):=Fintype.ofFinite _

private theorem weighted_edge_partition (g : I→ℕ) :
    (∑a : Edge l,g a.1)=(∑a : DirtyEdge r l P,g a.val.1)+
      ∑a : CleanEdge r l P,g a.val.1:=by
  have he:=(Equiv.sumCompl (fun a : Edge l=>∃b,CleanPartner r l P a b)).sum_comp
    (fun a : Edge l=>g a.1)
  rw [Fintype.sum_sum_type] at he
  simpa only [Equiv.sumCompl_apply_inl,Equiv.sumCompl_apply_inr,Nat.add_comm] using he.symm

private theorem clean_weighted_classes (g : I→ℕ) :
    (∑a : CleanEdge r l P,g a.val.1)=
      ∑q : CleanStrandClass r α l P,
        cleanStrandClassLength r α l P q*g (cleanStrandCopy r α l P q):=by
  have he:=(Equiv.sigmaFiberEquiv
    (fun a : CleanEdge r l P=>Quotient.mk (cleanStrandSetoid r α l P) a)).sum_comp
      (fun a : CleanEdge r l P=>g a.val.1)
  rw [Fintype.sum_sigma] at he
  calc
    _=∑q : CleanStrandClass r α l P,
        ∑a : CleanStrandClassFiber r α l P q,g a.val.val.1:=he.symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro q _
      have hc (a : CleanStrandClassFiber r α l P q) :
          g a.val.val.1=g (cleanStrandCopy r α l P q):=by
        exact congrArg g (congrArg (cleanStrandCopy r α l P) a.property)
      simp_rw [hc]
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card]
      rfl

theorem cleanRunUnits_length {N : ℕ} (A : CleanRunLabels r α l P N)
    (i : Fin N) (t : Fin 2) :
    cleanStrandClassLength r α l P (cleanLabeledStrand r α l P A i t)=
      cleanRunUnits r α l P A i+1:=by
  by_cases ht : t=0
  · rw [ht]
    exact cleanRunUnits_base r α l P A i
  · have ht1 : t=1:=by
      apply Fin.ext
      have hn : t.val≠0:=fun hv=>ht (Fin.ext hv)
      have hb:=t.isLt
      change t.val=1
      omega
    rw [ht1]
    have hm:=cleanStrandClassLength_mate r α l P (cleanLabeledStrand r α l P A i 0)
    rw [cleanLabeledStrand_mate,show (0 : Fin 2).rev=1 by decide] at hm
    exact hm.trans (cleanRunUnits_base r α l P A i)

private theorem clean_weighted_labeled {N : ℕ} (A : CleanRunLabels r α l P N) (g : I→ℕ) :
    (∑q : CleanStrandClass r α l P,
        cleanStrandClassLength r α l P q*g (cleanStrandCopy r α l P q))=
      ∑i : Fin N,(cleanRunUnits r α l P A i+1)*
        (g (cleanRunSource r α l P A i)+g (cleanRunTarget r α l P A i)):=by
  have he:=A.val.symm.sum_comp (fun q=>
    cleanStrandClassLength r α l P q*g (cleanStrandCopy r α l P q))
  calc
    _=∑z : Fin N×Fin 2,cleanStrandClassLength r α l P (A.val.symm z)*
        g (cleanStrandCopy r α l P (A.val.symm z)):=he.symm
    _=_:=by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_two]
      change cleanStrandClassLength r α l P (cleanLabeledStrand r α l P A i 0)*
          g (cleanRunSource r α l P A i)+
        cleanStrandClassLength r α l P (cleanLabeledStrand r α l P A i 1)*
          g (cleanRunTarget r α l P A i)=_
      rw [cleanRunUnits_length,cleanRunUnits_length]
      ring

/-- Full original edge partition into dirty edges and paired actual
component units. No reconstructed endpoint or length premise is used. -/
theorem weighted_original_lengths_eq_units {N : ℕ} (A : CleanRunLabels r α l P N) (g : I→ℕ) :
    (∑a : Edge l,g a.1)=(∑a : DirtyEdge r l P,g a.val.1)+
      ∑i : Fin N,(cleanRunUnits r α l P A i+1)*
        (g (cleanRunSource r α l P A i)+g (cleanRunTarget r α l P A i)):=by
  rw [weighted_edge_partition r l P g,clean_weighted_classes r α l P g,
    clean_weighted_labeled r α l P A g]

noncomputable def dirtyCopyLength (b : I) : ℕ:=
  ∑a : DirtyEdge r l P,if a.val.1=b then 1 else 0

noncomputable def cleanCopyBase {N : ℕ} (A : CleanRunLabels r α l P N) (b : I) : ℕ:=
  dirtyCopyLength r l P b+∑i : Fin N,
    incidentMultiplicity (cleanRunSource r α l P A) (cleanRunTarget r α l P A) b i

private theorem edge_copy_sum (b : I) : (∑a : Edge l,if a.1=b then (1 : ℕ) else 0)=l b:=by
  rw [Fintype.sum_sigma]
  calc
    _=∑c : I,if c=b then l c else 0:=by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c=b <;> simp [hc]
    _=l b:=by simp

/-- Actual mode identity, including same-copy paired loops with multiplicity2. -/
theorem original_length_eq_incidentMode {N : ℕ} (A : CleanRunLabels r α l P N) (b : I) :
    l b=incidentMode (cleanRunSource r α l P A) (cleanRunTarget r α l P A)
      (cleanCopyBase r α l P A) b (fun e=>cleanRunUnits r α l P A e):=by
  let src:=cleanRunSource r α l P A
  let tgt:=cleanRunTarget r α l P A
  let u:=cleanRunUnits r α l P A
  have hv : (∑e : incidentCoordinates src tgt b,incidentMultiplicity src tgt b e*u e)=
      ∑e : Fin N,((if src e=b then u e else 0)+(if tgt e=b then u e else 0)):=by
    rw [Finset.sum_coe_sort (incidentCoordinates src tgt b)
      (fun e : Fin N=>incidentMultiplicity src tgt b e*u e)]
    unfold incidentCoordinates
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hs : src e=b <;> by_cases ht : tgt e=b <;>
      simp [incidentMultiplicity,hs,ht,two_mul]
  have he:=weighted_original_lengths_eq_units r α l P A (fun c=>if c=b then 1 else 0)
  rw [edge_copy_sum] at he
  have hsum : (∑i : Fin N,(u i+1)*((if src i=b then 1 else 0)+(if tgt i=b then 1 else 0)))=
      (∑i : Fin N,incidentMultiplicity src tgt b i)+
        ∑i : Fin N,((if src i=b then u i else 0)+(if tgt i=b then u i else 0)):=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hs : src i=b <;> by_cases ht : tgt i=b <;>
      simp [incidentMultiplicity,hs,ht] <;> ring
  change l b=dirtyCopyLength r l P b+∑i : Fin N,
    (u i+1)*((if src i=b then 1 else 0)+(if tgt i=b then 1 else 0)) at he
  rw [hsum] at he
  change l b=(dirtyCopyLength r l P b+∑i : Fin N,incidentMultiplicity src tgt b i)+_
  change l b=(dirtyCopyLength r l P b+∑i : Fin N,incidentMultiplicity src tgt b i)+
    ∑e : incidentCoordinates src tgt b,incidentMultiplicity src tgt b e*u e
  rw [hv]
  omega

end Profile
end EllipsoidFitting.Graph.MultiWalkSource

end
