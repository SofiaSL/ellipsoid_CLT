import graph.multi.walk.clean.length_profile
import graph.multi.walk.open.clean
import graph.finite.open.layout_length_cast
import graph.multi.walk.clean.active_pair
import graph.finite.open.adjacent_boundary

/-!
# Open writer boundary

This module collects the following parts, each in its own section:

- `base_mass`: The actual affine base contains every dirty original cell and exactly one cell in each actual oriented strand. Its total size is therefore the true original dirty count plus twice the computed number 
- `label_multiplicity`: Exact fixed-index multiplicities of all actual oriented clean labels, and a bound on the actual run index read from the original raw word.
- `no_shared_end`: At an interior walk vertex every actual slot belongs to one of the four incident Gram ports. If a genuine clean cell pairs both incidents at that vertex, the complete generated row class is a singleto
- `open_erasure`: The actual same-copy clean cell computes its shortened length, both removed original positions, their chronological ordering, and the common fresh letter. Genuine raw restriction rebuilds the complete
- `open_writer_boundary`: The OPEN writer computes its sorted boundary from the actual last cell and its actual mate. Sorting is a deterministic chart change; the original ALL-label orientation is retained.
-/

/-! ## `base_mass` -/

section

/-! The actual affine base contains every dirty original cell and exactly
one cell in each actual oriented strand. Its total size is therefore the
true original dirty count plus twice the computed number of paired runs. -/
open scoped Classical BigOperators
namespace EllipsoidFitting.Graph.MultiWalkSource
open FiniteUniformAverage
variable {F R I : Type} [Fintype R] [Fintype I]
section Mass
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
noncomputable local instance : Fintype (DirtyEdge r l P):=Fintype.ofFinite _

 theorem original_total_length_eq_dirty_base_units {N : ℕ} (A : CleanRunLabels r α l P N) :
    (∑b : I,l b)=Nat.card (DirtyEdge r l P)+2*N+
      2*(∑i : Fin N,cleanRunUnits r α l P A i):=by
  have he:=weighted_original_lengths_eq_units r α l P A (fun _=>1)
  change (∑a : Edge l,(1 : ℕ))=(∑a : DirtyEdge r l P,(1 : ℕ))+
    ∑i : Fin N,(cleanRunUnits r α l P A i+1)*(1+1) at he
  have hleft : (∑a : Edge l,(1 : ℕ))=∑b : I,l b:=by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.cast_id]
    simpa only [Fintype.card_fin] using (Fintype.card_sigma (α:=fun b : I=>Fin (l b)))
  have hdirty : (∑a : DirtyEdge r l P,(1 : ℕ))=Nat.card (DirtyEdge r l P):=by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card,Nat.cast_id]
  have hright : (∑i : Fin N,(cleanRunUnits r α l P A i+1)*(1+1))=
      2*N+2*(∑i : Fin N,cleanRunUnits r α l P A i):=by
    simp_rw [Nat.add_mul,Nat.one_mul]
    rw [Finset.sum_add_distrib,←Finset.sum_mul]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    ring
  rw [hleft,hdirty,hright] at he
  omega

 theorem cleanCopyBase_total {N : ℕ} (A : CleanRunLabels r α l P N) :
    (∑b : I,cleanCopyBase r α l P A b)=Nat.card (DirtyEdge r l P)+2*N:=by
  have he:=original_total_length_eq_dirty_base_units r α l P A
  have hm : (∑b : I,l b)=∑b : I,
      incidentMode (cleanRunSource r α l P A) (cleanRunTarget r α l P A)
        (cleanCopyBase r α l P A) b (fun e=>cleanRunUnits r α l P A e):=
    Finset.sum_congr rfl (fun b _=>original_length_eq_incidentMode r α l P A b)
  rw [sum_incident_modes] at hm
  omega
end Mass
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `label_multiplicity` -/

section

/-! Exact fixed-index multiplicities of all actual oriented clean labels,
and a bound on the actual run index read from the original raw word. -/
open scoped BigOperators Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
variable {F R I : Type} [Fintype R] [Fintype I]
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)

theorem cleanRunLabels_count {N : ℕ} (E : CleanRunLabels r α l P N) :
    N=cleanRunCount r α l P:=by
  have h:=Nat.card_congr E.val
  rw [cleanStrandClass_card] at h
  simp only [Nat.card_prod,Nat.card_fin] at h
  omega

theorem cleanRunLabels_card_at (N : ℕ) :
    Nat.card (CleanRunLabels r α l P N)=
      if N=cleanRunCount r α l P then 2^N*N.factorial else 0:=by
  by_cases h : N=cleanRunCount r α l P
  · subst N
    simpa only [ite_true] using cleanRunLabels_card r α l P
  · let : IsEmpty (CleanRunLabels r α l P N):=
      ⟨fun E=>h (cleanRunLabels_count r α l P E)⟩
    simp only [h,ite_false,Nat.card_of_isEmpty]

theorem twice_cleanRunCount_le_original_length :
    2*cleanRunCount r α l P≤∑b,l b:=by
  have h:=original_total_length_eq_dirty_base_units r α l P (cleanCanonicalRunLabels r α l P)
  omega

end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `no_shared_end` -/

section

/-! At an interior walk vertex every actual slot belongs to one of the
four incident Gram ports. If a genuine clean cell pairs both incidents
at that vertex, the complete generated row class is a singleton, even
with arbitrary retained endpoint sources. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open InitialWrapHermite
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor_spec)
variable {F R I : Type} [Fintype R] [Fintype I]

omit [Fintype R] [Fintype I] in
theorem rowSetoid_singleton_of_mate_closed (r : F→ℕ) (α : F→ Attachment R I)
    (l : I→ℕ) (P : RawPairing r l) (v : Row R I l)
    (hc : ∀z : GlobalSlots (degree r l),factorRow α l z.1=v→ factorRow α l (P.val z).1=v) :
    ∀w,(rowSetoid r α l P).r w v→ w=v:=by
  let f : Row R I l→ Prop:=fun w=>w=v
  have hle : rowSetoid r α l P≤ Setoid.ker f:=by
    apply Setoid.eqvGen_le
    intro x y h
    cases h with
    | mate z=>
      apply propext
      constructor
      · intro hz
        have hh:=hc (P.val z) hz
        simpa only [P.property.1] using hh
      · exact hc z
  intro w hw
  have he : (w=v)=(v=v):=hle hw
  exact Eq.mp he.symm rfl

omit [Fintype R] [Fintype I] in
theorem adjacent_gram_slot_covers (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (b : I) (e f : Fin (l b)) (hef : e.val+1=f.val)
    (z : GlobalSlots (degree r l)) (hz : factorRow α l z.1=.inr ⟨b,e.succ⟩) :
    (∃u : Fin 2,z=gramSlot r l ⟨b,e⟩ u 1) ∨
      (∃u : Fin 2,z=gramSlot r l ⟨b,f⟩ u 0):=by
  rcases z with ⟨x,v⟩
  cases x with
  | inl a=>
    change attachRow l (α a)=.inr ⟨b,e.succ⟩ at hz
    cases hα : α a with
    | inl q=>rw [hα] at hz;cases hz
    | inr q=>
      rcases q with ⟨j,t⟩
      rw [hα] at hz
      have hc : j=b:=Option.some.inj (congrArg (fun q : Row R I l=>
        match q with | .inl _=>none | .inr q=>some q.1) hz)
      subst j
      have hv:=congrArg (fun q : Row R I l=>match q with | .inl _=>0 | .inr q=>q.2.val) hz
      have he:=e.isLt
      have hf:=f.isLt
      fin_cases t
      · change 0=e.val+1 at hv;omega
      · change l b=e.val+1 at hv;omega
  | inr x=>
    rcases x with ⟨j,g,u⟩
    have hc : j=b:=Option.some.inj (congrArg (fun q : Row R I l=>
      match q with | .inl _=>none | .inr q=>some q.1) hz)
    subst j
    have hv:=congrArg (fun q : Row R I l=>match q with | .inl _=>0 | .inr q=>q.2.val) hz
    have hv0 : v=⟨0,by change 0<1;decide⟩:=by
      apply Fin.ext
      change v.val=0
      have hv:=v.isLt
      change v.val<1 at hv
      omega
    subst v
    fin_cases u
    · have hg : g=f:=Fin.ext (by change g.val=e.val+1 at hv;omega)
      subst g
      exact .inr ⟨0,rfl⟩
    · have hg : g=f:=Fin.ext (by change g.val=e.val+1 at hv;omega)
      subst g
      exact .inr ⟨1,rfl⟩
    · have hg : g=e:=Fin.ext (by change g.val+1=e.val+1 at hv;omega)
      subst g
      exact .inl ⟨0,rfl⟩
    · have hg : g=e:=Fin.ext (by change g.val+1=e.val+1 at hv;omega)
      subst g
      exact .inl ⟨1,rfl⟩

omit [Fintype R] [Fintype I] in
theorem adjacent_gram_cell_singleton (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (P : RawPairing r l) (b : I) (e f : Fin (l b)) (hef : e.val+1=f.val)
    (π : Equiv.Perm (Fin 2))
    (hm : ∀u : Fin 2,P.val (gramSlot r l ⟨b,e⟩ u 1)=gramSlot r l ⟨b,f⟩ (π u) 0) :
    ∀w,(rowSetoid r α l P).r w (.inr ⟨b,e.succ⟩)→ w=.inr ⟨b,e.succ⟩:=by
  have hrv (u : Fin 2) : P.val (gramSlot r l ⟨b,f⟩ u 0)=
      gramSlot r l ⟨b,e⟩ (π.symm u) 1:=by
    have hh:=congrArg P.val (hm (π.symm u))
    rw [P.property.1,Equiv.apply_symm_apply] at hh
    exact hh.symm
  have hrow : (endpointRow l ⟨b,f⟩ 0 : Row R I l)=.inr ⟨b,e.succ⟩:=by
    apply congrArg (fun i : Fin (l b+1)=>(Sum.inr (⟨b,i⟩ : WalkRow l) : Row R I l))
    exact Fin.ext hef.symm
  apply rowSetoid_singleton_of_mate_closed r α l P (.inr ⟨b,e.succ⟩)
  intro z hz
  rcases adjacent_gram_slot_covers r α l b e f hef z hz with ⟨u,rfl⟩|⟨u,rfl⟩
  · rw [hm,gramSlot_row]
    exact hrow
  · rw [hrv,gramSlot_row]
    rfl

 omit [Fintype R] [Fintype I] in
 theorem cleanCellEnd_shared_row_singleton (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (P : RawPairing r l) (z : CleanCellEnd r l P)
    (he : cleanCellEndRow (R:=R) r l P z=cleanCellEndRow (R:=R) r l P (cleanCellEndMate r l P z)) :
    ∀w,(rowSetoid r α l P).r w (cleanCellEndRow (R:=R) r l P z)→ w=cleanCellEndRow (R:=R) r l P z := by
  let A:=z.1.val
  let B:=(cleanMate r l P z.1).val
  let π:=(cleanCellData r l P z.1).1
  let η:=(cleanCellData r l P z.1).2
  have hAB : A≠B:=(cleanMate_relation r l P z.1).1
  have hrow : endpointRow l A z.2=endpointRow l B (η z.2):=he
  have hn:=endpointRow_eq_other_edge l A B z.2 (η z.2) hrow hAB
  have hs:=gramChronologicalNeighbor_spec l A B z.2 hn.1
  have hm (u t : Fin 2) : P.val (gramSlot r l A u t)=gramSlot r l B (π u) (η t):=
    cleanCellData_mates r l P z.1 u t
  rcases hA : A with ⟨i,a⟩
  rcases hB : B with ⟨j,b⟩
  rw [hA,hB] at hs hm
  have hc : j=i:=hs.1
  subst j
  by_cases ht : z.2=0
  · have hη : η 0=1:=by
      have hh : η 0=(0 : Fin 2).rev:=by simpa only [ht] using hn.2
      exact hh.trans (by decide)
    have hab : b.val+1=a.val:=by simpa only [ht,ite_true] using hs.2
    have hrev (u : Fin 2) : P.val (gramSlot r l ⟨i,b⟩ u 1)=
        gramSlot r l ⟨i,a⟩ (π.symm u) 0 := by
      have hh:=congrArg P.val (hm (π.symm u) 0)
      rw [hη,Equiv.apply_symm_apply,P.property.1] at hh
      exact hh.symm
    have hv : cleanCellEndRow (R:=R) r l P z=(.inr ⟨i,b.succ⟩ : Row R I l):=by
      change endpointRow l A z.2=_
      rw [ht,hA]
      apply congrArg (fun q : Fin (l i+1)=>(Sum.inr (⟨i,q⟩ : WalkRow l) : Row R I l))
      exact Fin.ext hab.symm
    rw [hv]
    exact adjacent_gram_cell_singleton r α l P i b a hab π.symm hrev
  · have ht1 : z.2=1:=by
      apply Fin.ext
      have hn0 : z.2.val≠0:=fun hv=>ht (Fin.ext hv)
      have hz:=z.2.isLt
      change z.2.val=1
      omega
    have hη : η 1=0:=by
      have hh : η 1=(1 : Fin 2).rev:=by simpa only [ht1] using hn.2
      exact hh.trans (by decide)
    have hab : a.val+1=b.val:=by
      have hh : b.val=a.val+1:=by simpa only [ht1,show (1 : Fin 2)≠0 by decide,ite_false] using hs.2
      exact hh.symm
    have hfor (u : Fin 2) : P.val (gramSlot r l ⟨i,a⟩ u 1)=
        gramSlot r l ⟨i,b⟩ (π u) 0 := by simpa only [hη] using hm u 1
    have hv : cleanCellEndRow (R:=R) r l P z=(.inr ⟨i,a.succ⟩ : Row R I l):=by
      change endpointRow l A z.2=_
      rw [ht1,hA]
      rfl
    rw [hv]
    exact adjacent_gram_cell_singleton r α l P i a b hab π hfor

 omit [Fintype R] [Fintype I] in
 theorem cleanCellEndRow_mate_ne_of_noSingleton (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ)
    (P : RawPairing r l) (hrows : NoSingletonRows r α l P) (z : CleanCellEnd r l P) :
    cleanCellEndRow (R:=R) r l P (cleanCellEndMate r l P z)≠cleanCellEndRow (R:=R) r l P z := by
  intro he
  obtain ⟨w,hw,hr⟩:=hrows (cleanCellEndRow (R:=R) r l P z)
  exact hw (cleanCellEnd_shared_row_singleton r α l P z he.symm w hr)
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `open_erasure` -/

section

/-! The actual same-copy clean cell computes its shortened length, both
removed original positions, their chronological ordering, and the common
fresh letter. Genuine raw restriction rebuilds the complete input. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical.Stationary (setLength setLength_same)
variable {F I : Type} [Fintype I]

omit [Fintype I] in
private theorem edge_eq_of_copy_val_eq {l : I→ℕ} {a b : Edge l}
    (hc : a.1=b.1) (hv : a.2.val=b.2.val) : a=b:=by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  change i=j at hc
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext hv)

omit [Fintype I] in
private theorem edgeLengthCast_index {l k : I→ℕ} (h : l=k) (e : Edge l) :
    (edgeLengthCast h e).2.val=e.2.val:=by
  cases h
  rfl

section Cut
variable (r : F→ℕ) (l : I→ℕ) (P : RawPairing r l) (a : CleanEdge r l P)
variable (hcopy : (cleanMate r l P a).val.1=a.val.1)

noncomputable def cleanOpenCopy : I:=a.val.1
noncomputable def cleanOpenLength : ℕ:=l (cleanOpenCopy r l P a)-2

include hcopy in
omit [Fintype I] in
theorem cleanOpen_pair_indices_ne : a.val.2.val≠(cleanMate r l P a).val.2.val:=by
  intro h
  exact (cleanMate_relation r l P a).1 (edge_eq_of_copy_val_eq hcopy.symm h)

include hcopy in
omit [Fintype I] in
theorem cleanOpenLength_eq : cleanOpenLength r l P a+2=l (cleanOpenCopy r l P a):=by
  have ha:=a.val.2.isLt
  have hb : (cleanMate r l P a).val.2.val< l a.val.1:=
    lt_of_lt_of_eq (cleanMate r l P a).val.2.isLt (congrArg l hcopy)
  have hn:=cleanOpen_pair_indices_ne r l P a hcopy
  change a.val.2.val< l (cleanOpenCopy r l P a) at ha
  change (cleanMate r l P a).val.2.val< l (cleanOpenCopy r l P a) at hb
  unfold cleanOpenLength
  omega

noncomputable def cleanOpenUpperLength : I→ℕ:=
  setLength l (cleanOpenCopy r l P a) (cleanOpenLength r l P a+2)
noncomputable def cleanOpenLowerLength : I→ℕ:=
  setLength l (cleanOpenCopy r l P a) (cleanOpenLength r l P a)

include hcopy in
omit [Fintype I] in
theorem cleanOpenUpperLength_eq : cleanOpenUpperLength r l P a=l:=by
  funext j
  unfold cleanOpenUpperLength
  rw [cleanOpenLength_eq r l P a hcopy]
  unfold setLength
  split_ifs with h
  · subst j;rfl
  · rfl

noncomputable def cleanOpenPivotA : Fin (cleanOpenLength r l P a+2):=
  ⟨a.val.2.val,by rw [cleanOpenLength_eq r l P a hcopy];exact a.val.2.isLt⟩
noncomputable def cleanOpenPivotB : Fin (cleanOpenLength r l P a+2):=
  ⟨(cleanMate r l P a).val.2.val,by
    rw [cleanOpenLength_eq r l P a hcopy]
    change (cleanMate r l P a).val.2.val< l a.val.1
    rw [←hcopy]
    exact (cleanMate r l P a).val.2.isLt⟩

noncomputable def cleanOpenLeftPivot : Fin (cleanOpenLength r l P a+2):=
  if cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy
    then cleanOpenPivotA r l P a hcopy else cleanOpenPivotB r l P a hcopy
noncomputable def cleanOpenRightPivot : Fin (cleanOpenLength r l P a+2):=
  if cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy
    then cleanOpenPivotB r l P a hcopy else cleanOpenPivotA r l P a hcopy

omit [Fintype I] in
theorem cleanOpen_pivots_lt : cleanOpenLeftPivot r l P a hcopy< cleanOpenRightPivot r l P a hcopy:=by
  unfold cleanOpenLeftPivot cleanOpenRightPivot
  split_ifs with h
  · exact h
  · have hn:=cleanOpen_pair_indices_ne r l P a hcopy
    change ¬a.val.2.val<(cleanMate r l P a).val.2.val at h
    change (cleanMate r l P a).val.2.val< a.val.2.val
    omega

noncomputable def cleanOpenLayout : FiniteOpenDoubleGap.Layout (cleanOpenLength r l P a):=
  FiniteOpenDoubleGap.removedPairLayout (cleanOpenLeftPivot r l P a hcopy)
    (cleanOpenRightPivot r l P a hcopy) (cleanOpen_pivots_lt r l P a hcopy)
noncomputable def cleanOpenNormalizedRaw : RawPairing r (cleanOpenUpperLength r l P a):=
  rawLengthCast r (cleanOpenUpperLength_eq r l P a hcopy).symm P
noncomputable def cleanOpenNormalizedCell : CleanEdge r (cleanOpenUpperLength r l P a)
    (cleanOpenNormalizedRaw r l P a hcopy):=
  cleanEdgeLengthCast r (cleanOpenUpperLength_eq r l P a hcopy).symm P
    (if cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy then a else cleanMate r l P a)

omit [Fintype I] in
theorem cleanOpenNormalizedCell_left :
    (cleanOpenNormalizedCell r l P a hcopy).val=
      (⟨cleanOpenCopy r l P a,Fin.cast (setLength_same l (cleanOpenCopy r l P a)
        (cleanOpenLength r l P a+2)).symm
        (FiniteOpenDoubleGap.edgeEquiv (cleanOpenLayout r l P a hcopy) (.inr 0))⟩ :
        Edge (cleanOpenUpperLength r l P a)):=by
  change (edgeLengthCast (cleanOpenUpperLength_eq r l P a hcopy).symm
    (if cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy then a else cleanMate r l P a).val)=
      (⟨cleanOpenCopy r l P a,Fin.cast (setLength_same l (cleanOpenCopy r l P a)
        (cleanOpenLength r l P a+2)).symm (cleanOpenLeftPivot r l P a hcopy)⟩ :
        Edge (cleanOpenUpperLength r l P a))
  apply edge_eq_of_copy_val_eq
  · change (if cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy
      then a else cleanMate r l P a).val.1=a.val.1
    by_cases h : cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
      exact hcopy
  · rw [edgeLengthCast_index]
    change (if cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy
      then a else cleanMate r l P a).val.2.val=(cleanOpenLeftPivot r l P a hcopy).val
    by_cases h : cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy
    · have hz : (if cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy
          then a else cleanMate r l P a)=a:=ite_eq_left h
      have hp : cleanOpenLeftPivot r l P a hcopy=cleanOpenPivotA r l P a hcopy:=ite_eq_left h
      exact (congrArg (fun z : CleanEdge r l P=>z.val.2.val) hz).trans
        (congrArg (fun e : Fin (cleanOpenLength r l P a+2)=>e.val) hp).symm
    · have hz : (if cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy
          then a else cleanMate r l P a)=cleanMate r l P a:=ite_eq_right h
      have hp : cleanOpenLeftPivot r l P a hcopy=cleanOpenPivotB r l P a hcopy:=ite_eq_right h
      exact (congrArg (fun z : CleanEdge r l P=>z.val.2.val) hz).trans
        (congrArg (fun e : Fin (cleanOpenLength r l P a+2)=>e.val) hp).symm

omit [Fintype I] in
theorem cleanOpenNormalizedCell_right :
    (cleanMate r (cleanOpenUpperLength r l P a) (cleanOpenNormalizedRaw r l P a hcopy)
      (cleanOpenNormalizedCell r l P a hcopy)).val=
      (⟨cleanOpenCopy r l P a,Fin.cast (setLength_same l (cleanOpenCopy r l P a)
        (cleanOpenLength r l P a+2)).symm
        (FiniteOpenDoubleGap.edgeEquiv (cleanOpenLayout r l P a hcopy) (.inr 1))⟩ :
        Edge (cleanOpenUpperLength r l P a)):=by
  let z : CleanEdge r l P:=
    if cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy then a else cleanMate r l P a
  have hm:=congrArg (fun c : CleanEdge r (cleanOpenUpperLength r l P a)
      (rawLengthCast r (cleanOpenUpperLength_eq r l P a hcopy).symm P)=>c.val)
    (cleanEdgeLengthCast_mate r (cleanOpenUpperLength_eq r l P a hcopy).symm P z)
  change (cleanMate r (cleanOpenUpperLength r l P a)
    (rawLengthCast r (cleanOpenUpperLength_eq r l P a hcopy).symm P)
    (cleanEdgeLengthCast r (cleanOpenUpperLength_eq r l P a hcopy).symm P z)).val=_
  refine hm.trans ?_
  change (edgeLengthCast (cleanOpenUpperLength_eq r l P a hcopy).symm
    (cleanMate r l P z).val)=
      (⟨cleanOpenCopy r l P a,Fin.cast (setLength_same l (cleanOpenCopy r l P a)
        (cleanOpenLength r l P a+2)).symm
        (FiniteOpenDoubleGap.edgeEquiv (cleanOpenLayout r l P a hcopy) (.inr 1))⟩ :
        Edge (cleanOpenUpperLength r l P a))
  have hr : FiniteOpenDoubleGap.edgeEquiv (cleanOpenLayout r l P a hcopy) (.inr 1)=
      cleanOpenRightPivot r l P a hcopy:=
    FiniteOpenDoubleGap.removedPairLayout_right _ _ _
  rw [hr]
  apply edge_eq_of_copy_val_eq
  · change (cleanMate r l P z).val.1=a.val.1
    by_cases h : cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy
    · simpa only [z,ite_eq_left h] using hcopy
    · have hz : z=cleanMate r l P a:=ite_eq_right h
      rw [hz,cleanMate_involutive r l P a]
  · rw [edgeLengthCast_index]
    change (cleanMate r l P z).val.2.val=(cleanOpenRightPivot r l P a hcopy).val
    by_cases h : cleanOpenPivotA r l P a hcopy< cleanOpenPivotB r l P a hcopy
    · have hz : z=a:=ite_eq_left h
      have hp : cleanOpenRightPivot r l P a hcopy=cleanOpenPivotB r l P a hcopy:=ite_eq_left h
      exact (congrArg (fun z : CleanEdge r l P=>(cleanMate r l P z).val.2.val) hz).trans
        (congrArg (fun e : Fin (cleanOpenLength r l P a+2)=>e.val) hp).symm
    · have hz : z=cleanMate r l P a:=ite_eq_right h
      have hp : cleanOpenRightPivot r l P a hcopy=cleanOpenPivotA r l P a hcopy:=ite_eq_right h
      have hv : (cleanMate r l P z).val.2.val=a.val.2.val:=
        congrArg (fun z : CleanEdge r l P=>z.val.2.val)
          ((congrArg (cleanMate r l P) hz).trans (cleanMate_involutive r l P a))
      exact hv.trans (congrArg (fun e : Fin (cleanOpenLength r l P a+2)=>e.val) hp).symm

noncomputable def cleanOpenErasedRaw : RawPairing r (cleanOpenLowerLength r l P a):=
  OpenClean.cleanCellErasedRaw r l (cleanOpenCopy r l P a) (cleanOpenLayout r l P a hcopy)
    (cleanOpenNormalizedRaw r l P a hcopy) (cleanOpenNormalizedCell r l P a hcopy)
    (cleanOpenNormalizedCell_left r l P a hcopy) (cleanOpenNormalizedCell_right r l P a hcopy)

omit [Fintype I] in
theorem cleanOpenErasedRaw_rebuild :
    rawLengthCast r (cleanOpenUpperLength_eq r l P a hcopy)
      (OpenClean.rawInsert r l (cleanOpenCopy r l P a) (cleanOpenLayout r l P a hcopy)
        (OpenClean.primarySide (cleanCellData r (cleanOpenUpperLength r l P a)
          (cleanOpenNormalizedRaw r l P a hcopy) (cleanOpenNormalizedCell r l P a hcopy)).2)
        (cleanCellData r (cleanOpenUpperLength r l P a)
          (cleanOpenNormalizedRaw r l P a hcopy) (cleanOpenNormalizedCell r l P a hcopy)).1
        (cleanOpenErasedRaw r l P a hcopy))=P:=by
  have h:=OpenClean.cleanCellErasedRaw_rebuild r l (cleanOpenCopy r l P a)
    (cleanOpenLayout r l P a hcopy) (cleanOpenNormalizedRaw r l P a hcopy)
    (cleanOpenNormalizedCell r l P a hcopy)
    (cleanOpenNormalizedCell_left r l P a hcopy) (cleanOpenNormalizedCell_right r l P a hcopy)
  have hc:=congrArg (rawLengthCast r (cleanOpenUpperLength_eq r l P a hcopy)) h
  exact hc.trans (rawLengthCast_inverse r (cleanOpenUpperLength_eq r l P a hcopy) P)

end Cut
end EllipsoidFitting.Graph.MultiWalkSource

end

/-! ## `open_writer_boundary` -/

section

/-! The OPEN writer computes its sorted boundary from the actual
last cell and its actual mate. Sorting is a deterministic chart change;
the original ALL-label orientation is retained. -/
open scoped Classical
namespace EllipsoidFitting.Graph.MultiWalkSource
open CompressedLiftGram.SchurSourcePhysical (gramChronologicalNeighbor)
variable {F R I : Type} [Fintype R] [Fintype I]
section WriterBoundary
variable (r : F→ℕ) (α : F→ Attachment R I) (l : I→ℕ) (P : RawPairing r l)
  {N : ℕ} (E : CleanRunLabels r α l P N) (i : Fin N)
  (hcopy : (cleanActiveMate r α l P E i).val.1=(cleanActiveLast r α l P E i).val.1)
local notation "A" => cleanActiveLast r α l P E i
local notation "anchor" => cleanActiveAnchor r α l P E i
local notation "side" => cleanActiveSide r α l P E i

include hcopy in
theorem cleanActiveAnchor_copy (j : Fin 2) :
    (anchor j).val.1=(A).val.1:=by
  by_cases hj : j=0
  · simp only [cleanActiveAnchor,ite_eq_left hj]
  · simpa only [cleanActiveAnchor,ite_eq_right hj] using hcopy

theorem cleanActiveAnchor_injective : Function.Injective anchor:=by
  intro j k h
  have hj : E.val (Quotient.mk _ (anchor j))=(i,j):=by
    rw [cleanActiveAnchor_class]
    exact E.val.apply_symm_apply _
  have hk : E.val (Quotient.mk _ (anchor k))=(i,k):=by
    rw [cleanActiveAnchor_class]
    exact E.val.apply_symm_apply _
  exact congrArg Prod.snd (hj.symm.trans ((congrArg (fun a : CleanEdge r l P=>
    E.val (Quotient.mk _ a)) h).trans hk))

noncomputable def cleanActiveOpenWriterIndex (j : Fin 2) : Fin (l (A).val.1):=
  ⟨(anchor j).val.2.val,by
    have h:=(anchor j).val.2.isLt
    simpa only [cleanActiveAnchor_copy r α l P E i hcopy j] using h⟩

omit [Fintype I] in
theorem originalEdge_eq_of_copy_value {k : I→ℕ} {c d : Edge k}
    (hc : c.1=d.1) (hv : c.2.val=d.2.val) : c=d:=by
  rcases c with ⟨j,c⟩
  rcases d with ⟨k,d⟩
  change j=k at hc
  subst k
  exact congrArg (Sigma.mk j) (Fin.ext hv)

theorem cleanActiveOpenWriterIndex_injective :
    Function.Injective (cleanActiveOpenWriterIndex r α l P E i hcopy):=by
  intro j k h
  apply cleanActiveAnchor_injective r α l P E i
  apply Subtype.ext
  exact originalEdge_eq_of_copy_value
    ((cleanActiveAnchor_copy r α l P E i hcopy j).trans
      (cleanActiveAnchor_copy r α l P E i hcopy k).symm) (congrArg Fin.val h)

noncomputable def cleanActiveOpenWriterEndpoints :
    Fin 2↪(Fin (l (A).val.1)×Fin 2) where
  toFun j:=(cleanActiveOpenWriterIndex r α l P E i hcopy j,side j)
  inj':=fun _ _ h=>cleanActiveOpenWriterIndex_injective r α l P E i hcopy
    (congrArg Prod.fst h)

noncomputable def cleanActiveOpenWriterOrder : Equiv.Perm (Fin 2):=
  FiniteOpenDoubleGap.endpointSortOrder (cleanActiveOpenWriterEndpoints r α l P E i hcopy)

noncomputable def cleanActiveOpenWriterBoundary : FiniteOpenDoubleGap.Boundary (l (A).val.1):=
  FiniteOpenDoubleGap.sortedBoundary (cleanActiveOpenWriterEndpoints r α l P E i hcopy)

noncomputable def cleanActiveOpenWriterAnchor (j : Fin 2) : CleanEdge r l P:=
  anchor (cleanActiveOpenWriterOrder r α l P E i hcopy j)

@[simp] theorem cleanActiveOpenWriterBoundary_side (j : Fin 2) :
    (cleanActiveOpenWriterBoundary r α l P E i hcopy).side j=
      side (cleanActiveOpenWriterOrder r α l P E i hcopy j):=rfl

theorem cleanActiveOpenWriterAnchor_label (j : Fin 2) :
    E.val (Quotient.mk _ (cleanActiveOpenWriterAnchor r α l P E i hcopy j))=
      (i,cleanActiveOpenWriterOrder r α l P E i hcopy j):=by
  change E.val (Quotient.mk _ (anchor _))=_
  rw [cleanActiveAnchor_class]
  exact E.val.apply_symm_apply _

theorem cleanActiveOpenWriterAnchor_no_enabled (j : Fin 2) (d : CleanEdge r l P) :
    ¬(CleanGoodEnd r α l P (cleanActiveOpenWriterAnchor r α l P E i hcopy j,
        (cleanActiveOpenWriterBoundary r α l P E i hcopy).side j) ∧
      gramChronologicalNeighbor l (cleanActiveOpenWriterAnchor r α l P E i hcopy j).val
        ((cleanActiveOpenWriterBoundary r α l P E i hcopy).side j)=some d.val):=by
  rintro ⟨hG,hn⟩
  exact cleanActiveAnchor_no_enabled r α l P E i
    (cleanActiveOpenWriterOrder r α l P E i hcopy j) d hG hn

theorem cleanActiveOpenWriterBoundary_primary_side :
    (cleanActiveOpenWriterBoundary r α l P E i hcopy).side
      ((cleanActiveOpenWriterOrder r α l P E i hcopy).symm 0)=1:=by
  rw [cleanActiveOpenWriterBoundary_side,Equiv.apply_symm_apply]
  rfl

theorem cleanActiveOpenWriterAnchor_primary :
    cleanActiveOpenWriterAnchor r α l P E i hcopy
      ((cleanActiveOpenWriterOrder r α l P E i hcopy).symm 0)=A:=by
  unfold cleanActiveOpenWriterAnchor
  rw [Equiv.apply_symm_apply]
  rfl
end WriterBoundary
end EllipsoidFitting.Graph.MultiWalkSource

end
