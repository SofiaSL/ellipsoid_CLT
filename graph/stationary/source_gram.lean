import graph.stationary.source
import graph.pointed_label_gluing
import graph.vertical.root.pair.free.interval_label_coordinates
import graph.offdiag.gram.zero.deficit_minimal

/-!
# Source gram

This module collects the following parts, each in its own section:

- `source_gram_row_labels`: Actual row labels of a stationary-source graft. The old generated row classes and the local sample classes share precisely the literal insertion root in the candidate domain. Every original mate prese
- `source_gram_row_quotient`: The actual generated row quotient of a stationary-source leading insertion is the shared-root pushout. Both inverse maps are derived from original mate paths and the local zero-deficit boundary chain.
- `source_gram_deficit`: A genuine leading insertion preserves the original Gaussian dimension exponent for every stationary source. The constant source normalization is retained; no independent source-kernel or deficit equat
- `source_gram_label_product`: Exact numerical labels of a stationary leading insertion. The old and local row labels share one literal sample root; coordinate labels are independent. This is a computed equivalence of full finite l
- `source_gram_label_coordinates`: Literal coordinates of the exact stationary label product. Retained source injections and output-circle weights can be checked on these point equalities; no source validity or numerical reader is assu
-/

/-! ## `source_gram_row_labels` -/

section

/-! Actual row labels of a stationary-source graft. The old generated
row classes and the local sample classes share precisely the literal
insertion root in the candidate domain. Every original mate preserves
this label; the reverse kernel statement is proved separately. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram FinitePartitionCycles
open VerticalRootPairGramWick.FreeInterval (oldEdge)
variable {F R : Type} {n t : ℕ}

 theorem retainedPosition_zero (p : Fin (n+1)) :
    retainedPosition (t:=t) p 0=0:=by
  apply Fin.ext
  change (if p.val<0 then 0+t else 0)=0
  simp

 theorem retainedPosition_succ (p : Fin (n+1)) (e : Fin n) :
    retainedPosition (t:=t) p e.succ=(oldEdge (t:=t) p e).succ:=by
  apply Fin.ext
  change (if p.val< e.val+1 then e.val+1+t else e.val+1)=
    (if e.val< p.val then e.val else e.val+t)+1
  split_ifs <;> omega

 theorem retainedPosition_left_value {Z : Type} (p : Fin (n+1)) (A : Fin (n+t+1)→ Z)
    (hjoin : A (intervalPosition p 0)=A (intervalPosition p (Fin.last t))) (e : Fin n) :
    A (retainedPosition (t:=t) p e.castSucc)=A (oldEdge (t:=t) p e).castSucc:=by
  by_cases he : e.val=p.val
  · have h0 : retainedPosition (t:=t) p e.castSucc=intervalPosition p 0:=by
      apply Fin.ext
      change (if p.val< e.val then e.val+t else e.val)=p.val+0
      simp [he]
    have h1 : (oldEdge (t:=t) p e).castSucc=intervalPosition p (Fin.last t):=by
      apply Fin.ext
      change (if e.val< p.val then e.val else e.val+t)=p.val+t
      simp [he]
    rw [h0,h1]
    exact hjoin
  · apply congrArg A
    apply Fin.ext
    change (if p.val< e.val then e.val+t else e.val)=
      (if e.val< p.val then e.val else e.val+t)
    split_ifs <;> omega

 theorem retainedPosition_last_value {Z : Type} (p : Fin (n+1)) (A : Fin (n+t+1)→ Z)
    (hjoin : A (intervalPosition p 0)=A (intervalPosition p (Fin.last t))) :
    A (retainedPosition (t:=t) p (Fin.last n))=A (Fin.last (n+t)):=by
  by_cases hp : p.val=n
  · have h0 : retainedPosition (t:=t) p (Fin.last n)=intervalPosition p 0:=by
      apply Fin.ext
      change (if p.val< n then n+t else n)=p.val+0
      simp [hp]
    have h1 : (Fin.last (n+t) : Fin (n+t+1))=intervalPosition p (Fin.last t):=by
      apply Fin.ext
      change n+t=p.val+t
      rw [hp]
    rw [h0,h1]
    exact hjoin
  · apply congrArg A
    apply Fin.ext
    change (if p.val< n then n+t else n)=n+t
    have hlt : p.val< n:=by have h:=p.isLt;omega
    simp [hlt]

noncomputable def oldRowRoot (r : F→ℕ) (a : F→ R ⊕ Fin 2) (p : Fin (n+1)) (P : RawPairing r n) :
    Quotient (rowSetoid r a n P):=Quotient.mk _ (.inr p)

abbrev RowDomain (r : F→ℕ) (a : F→ R ⊕ Fin 2) (p : Fin (n+1))
    (g : GramWickPattern t) (ht : 0< t) (P : RawPairing r n):=
  SharedRootDomain (oldRowRoot r a p P) (EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht)

noncomputable def rowRight (r : F→ℕ) (a : F→ R ⊕ Fin 2) (p : Fin (n+1))
    (g : GramWickPattern t) (ht : 0< t) (P : RawPairing r n)
    (x : Quotient g.sample) : RowDomain r a p g ht P:=
  sharedRootRight (oldRowRoot r a p P) (EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht) x

noncomputable def rowLabel (r : F→ℕ) (a : F→ R ⊕ Fin 2) (p : Fin (n+1))
    (g : GramWickPattern t) (ht : 0< t) (P : RawPairing r n)
    (x : PhysicalRow R (n+t)) : RowDomain r a p g ht P:=
  match (rowEquiv (t:=t) p).symm x with
  | .inl q=>.inl (Quotient.mk _ q)
  | .inr j=>rowRight r a p g ht P (Quotient.mk g.sample (openedIndexFold ht j.succ))

section Labels
variable (r : F→ℕ) (a : F→ R ⊕ Fin 2) (p : Fin (n+1))
  (g : GramWickPattern t) (ht : 0< t) (P : RawPairing r n)

 theorem rowLabel_old (x : PhysicalRow R n) :
    rowLabel r a p g ht P (rowEquiv (t:=t) p (.inl x))=.inl (Quotient.mk _ x):=by
  simp only [rowLabel,Equiv.symm_apply_apply]

 theorem rowLabel_new (j : Fin t) :
    rowLabel r a p g ht P (rowEquiv (t:=t) p (.inr j))=
      rowRight r a p g ht P (Quotient.mk g.sample (openedIndexFold ht j.succ)):=by
  simp only [rowLabel,Equiv.symm_apply_apply]

 theorem rowLabel_interval (q : Fin (t+1)) :
    rowLabel r a p g ht P (.inr (intervalPosition p q))=
      rowRight r a p g ht P (Quotient.mk g.sample (openedIndexFold ht q)):=by
  induction q using Fin.cases with
  | zero=>
    rw [←rowEquiv_boundary_zero,rowLabel_old]
    have hz : openedIndexFold ht (0 : Fin (t+1))=(⟨0,ht⟩ : Fin t):=by
      apply Fin.ext
      exact Nat.zero_mod t
    rw [hz]
    exact (sharedRootRight_root (oldRowRoot r a p P) (EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht)).symm
  | succ j=>rw [←rowEquiv_new,rowLabel_new]

 theorem rowLabel_boundary :
    rowLabel r a p g ht P (.inr (intervalPosition p (0 : Fin (t+1))))=
      rowLabel r a p g ht P (.inr (intervalPosition p (Fin.last t))):=by
  rw [rowLabel_interval,rowLabel_interval,openedIndexFold_last]
  have hz : openedIndexFold ht (0 : Fin (t+1))=(⟨0,ht⟩ : Fin t):=by
    apply Fin.ext
    exact Nat.zero_mod t
  rw [hz]

 theorem rowLabel_source (x : R) :
    rowLabel r a p g ht P (.inl x)=.inl (Quotient.mk _ (.inl x)):=by
  have h:=rowLabel_old r a p g ht P (.inl x)
  rw [rowEquiv_source] at h
  exact h

 theorem rowLabel_retained (q : Fin (n+1)) :
    rowLabel r a p g ht P (.inr (retainedPosition (t:=t) p q))=.inl (Quotient.mk _ (.inr q)):=by
  have h:=rowLabel_old r a p g ht P (.inr q)
  rw [rowEquiv_walk] at h
  exact h

 theorem rowLabel_walk_zero :
    rowLabel r a p g ht P (.inr (0 : Fin (n+t+1)))=.inl (Quotient.mk _ (.inr (0 : Fin (n+1)))):=by
  have h:=rowLabel_retained r a p g ht P (0 : Fin (n+1))
  rw [retainedPosition_zero] at h
  exact h

 theorem rowLabel_walk_last :
    rowLabel r a p g ht P (.inr (Fin.last (n+t)))=.inl (Quotient.mk _ (.inr (Fin.last n))):=by
  have h:=retainedPosition_last_value p (fun q=>rowLabel r a p g ht P (.inr q))
    (rowLabel_boundary r a p g ht P)
  exact h.symm.trans (rowLabel_retained r a p g ht P _)

 theorem rowLabel_retained_left (e : Fin n) :
    rowLabel r a p g ht P (.inr (oldEdge (t:=t) p e).castSucc)=
      .inl (Quotient.mk _ (.inr e.castSucc)):=by
  have h:=retainedPosition_left_value p (fun q=>rowLabel r a p g ht P (.inr q))
    (rowLabel_boundary r a p g ht P) e
  exact h.symm.trans (rowLabel_retained r a p g ht P _)

 theorem rowLabel_retained_right (e : Fin n) :
    rowLabel r a p g ht P (.inr (oldEdge (t:=t) p e).succ)=.inl (Quotient.mk _ (.inr e.succ)):=by
  rw [←retainedPosition_succ]
  exact rowLabel_retained r a p g ht P _

 theorem factorRow_old_label (f : Factor F n) :
    rowLabel r a p g ht P (factorRow a (n+t) (factorEquiv (t:=t) p (.inl f)))=
      .inl (Quotient.mk _ (factorRow a n f)):=by
  cases f with
  | inl f=>
    rw [factorEquiv_source]
    cases ha : a f with
    | inl q=>simpa only [factorRow,ha,Sum.map_inl,id_eq] using rowLabel_source r a p g ht P q
    | inr u=>
      fin_cases u
      · simpa [factorRow,ha,endpoint] using rowLabel_walk_zero r a p g ht P
      · simpa [factorRow,ha,endpoint] using
          rowLabel_walk_last r a p g ht P
  | inr f=>
    rcases f with ⟨e,u⟩
    rw [factorEquiv_old]
    fin_cases u
    · exact rowLabel_retained_left r a p g ht P e
    · exact rowLabel_retained_left r a p g ht P e
    · exact rowLabel_retained_right r a p g ht P e
    · exact rowLabel_retained_right r a p g ht P e

 theorem slotRow_old_label (z : GlobalSlots (degree r n)) :
    rowLabel r a p g ht P (factorRow a (n+t) (slotEquiv (t:=t) r p (.inl z)).1)=
      .inl (Quotient.mk _ (factorRow a n z.1)):=by
  rw [slotEquiv_old_factor,factorRow_old_label]

 theorem slotRow_new_label (z : GramWickSlot t) :
    rowLabel r a p g ht P (factorRow a (n+t) (slotEquiv (t:=t) r p (.inr z)).1)=
      rowRight r a p g ht P (Quotient.mk g.sample (gramFactorSample z.1)):=by
  rw [slotRow_new,rowLabel_interval,gramFactorOpenedSample_fold]

 theorem rowSetoid_le_label (W : GramPatternPairing g) :
    rowSetoid r a (n+t) (rawInsert r p W.val P)≤ Setoid.ker (rowLabel r a p g ht P):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    obtain ⟨v,rfl⟩:=(slotEquiv (t:=t) r p).surjective z
    cases v with
    | inl z=>
      change rowLabel r a p g ht P (factorRow a (n+t)
        ((rawInsert r p W.val P).val (slotEquiv (t:=t) r p (.inl z))).1)=_
      rw [rawInsert_old,slotRow_old_label,slotRow_old_label]
      exact congrArg Sum.inl (Quotient.sound (rowSetoid_mate r a n P z))
    | inr z=>
      change rowLabel r a p g ht P (factorRow a (n+t)
        ((rawInsert r p W.val P).val (slotEquiv (t:=t) r p (.inr z))).1)=_
      rw [rawInsert_new,slotRow_new_label,slotRow_new_label]
      exact congrArg (rowRight r a p g ht P) (congrArg Prod.fst (W.property z))
end Labels
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_gram_row_quotient` -/

section

/-! The actual generated row quotient of a stationary-source leading
insertion is the shared-root pushout. Both inverse maps are derived
from original mate paths and the local zero-deficit boundary chain. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram FinitePartitionCycles
open VerticalRootPairGramWick.FreeInterval (oldEdge)
variable {F R : Type} {n t : ℕ}

noncomputable def oldRowMap (p : Fin (n+1)) (x : PhysicalRow R n) : PhysicalRow R (n+t):=
  rowEquiv (t:=t) p (.inl x)

section Lift
variable (r : F→ℕ) (a : F→ R ⊕ Fin 2) (p : Fin (n+1))
  (g : GramWickPattern t) (W : GramPatternPairing g) (ht : 0< t)
  (hδ : gramDimensionDeficit g=0) (P : RawPairing r n)
include ht hδ

 theorem factorRow_old_quotient (f : Factor F n) :
    Quotient.mk (rowSetoid r a (n+t) (rawInsert r p W.val P))
      (oldRowMap (t:=t) p (factorRow a n f))=
    Quotient.mk _ (factorRow a (n+t) (factorEquiv (t:=t) p (.inl f))):=by
  let T:=rowSetoid r a (n+t) (rawInsert r p W.val P)
  let A : Fin (n+t+1)→ Quotient T:=fun q=>Quotient.mk T (.inr q)
  have hj : A (intervalPosition p 0)=A (intervalPosition p (Fin.last t)):=
    Quotient.sound (leading_boundary_join r a p g W ht hδ P)
  have ha (q : Fin (n+1)) : Quotient.mk T (oldRowMap (t:=t) p (.inr q))=
      A (retainedPosition (t:=t) p q):=by
    rw [oldRowMap,rowEquiv_walk]
  have hz : Quotient.mk T (oldRowMap (t:=t) p (.inr (0 : Fin (n+1))))=A 0:=
    (ha 0).trans (congrArg A (retainedPosition_zero (t:=t) p))
  have hl : Quotient.mk T (oldRowMap (t:=t) p (.inr (Fin.last n)))=A (Fin.last (n+t)):=
    (ha _).trans (retainedPosition_last_value p A hj)
  have heL (e : Fin n) : Quotient.mk T (oldRowMap (t:=t) p (.inr e.castSucc))=
      A (oldEdge (t:=t) p e).castSucc:=
    (ha _).trans (retainedPosition_left_value p A hj e)
  have heR (e : Fin n) : Quotient.mk T (oldRowMap (t:=t) p (.inr e.succ))=
      A (oldEdge (t:=t) p e).succ:=
    (ha _).trans (congrArg A (retainedPosition_succ (t:=t) p e))
  cases f with
  | inl f=>
    rw [factorEquiv_source]
    cases hf : a f with
    | inl q=>
      change Quotient.mk T (oldRowMap (t:=t) p (Sum.map id (endpoint n) (a f)))=
        Quotient.mk T (Sum.map id (endpoint (n+t)) (a f))
      rw [hf]
      change Quotient.mk T (rowEquiv (t:=t) p (.inl (.inl q)))=Quotient.mk T (.inl q)
      rw [rowEquiv_source]
    | inr u=>
      fin_cases u
      · simpa [factorRow,hf,endpoint] using hz
      · simpa [factorRow,hf,endpoint] using hl
  | inr f=>
    rcases f with ⟨e,u⟩
    rw [factorEquiv_old]
    fin_cases u
    · exact heL e
    · exact heL e
    · exact heR e
    · exact heR e

 theorem oldSampleSetoid_lift : rowSetoid r a n P≤ Setoid.comap (oldRowMap (t:=t) p)
      (rowSetoid r a (n+t) (rawInsert r p W.val P)):=by
  apply Setoid.eqvGen_le
  intro x y h
  cases h with
  | mate z=>
    have hL:=Quotient.exact (factorRow_old_quotient r a p g W ht hδ P (P.val z).1)
    have hR:=Quotient.exact (factorRow_old_quotient r a p g W ht hδ P z.1)
    have hg:=rowSetoid_mate r a (n+t) (rawInsert r p W.val P) (slotEquiv (t:=t) r p (.inl z))
    rw [rawInsert_old,slotEquiv_old_factor,slotEquiv_old_factor] at hg
    exact (rowSetoid r a (n+t) (rawInsert r p W.val P)).trans hL
      ((rowSetoid r a (n+t) (rawInsert r p W.val P)).trans hg
        ((rowSetoid r a (n+t) (rawInsert r p W.val P)).symm hR))
end Lift

section Kernel
variable [Finite R] (r : F→ℕ) (a : F→ R ⊕ Fin 2) (p : Fin (n+1))
  (g : GramWickPattern t) (W : GramPatternPairing g) (ht : 0< t)
  (hδ : gramDimensionDeficit g=0) (P : RawPairing r n)
include ht hδ
local notation "intervalRow" => (fun q : Fin (t+1)=>(Sum.inr (intervalPosition p q) : PhysicalRow R (n+t)))
omit [Finite R] in
theorem localSampleSetoid_lift : g.sample≤ Setoid.comap
    (fun q : Fin t => intervalRow q.castSucc)
      (rowSetoid r a (n+t) (rawInsert r p W.val P)) := by
  intro q c hqc
  apply openedSampleSetoid_lift r a p W.val P
  rw [gramOpenedSampleSetoid_eq_comap_of_zero_deficit g W ht hδ]
  change g.sample.r (openedIndexFold ht q.castSucc) (openedIndexFold ht c.castSucc)
  rw [openedIndexFold_castSucc,openedIndexFold_castSucc]
  exact hqc

noncomputable def oldSampleMap : Quotient (rowSetoid r a n P) →
    Quotient (rowSetoid r a (n+t) (rawInsert r p W.val P)) :=
  Quotient.map (oldRowMap (t:=t) p) (fun _ _ h => oldSampleSetoid_lift r a p g W ht hδ P h)

noncomputable def localSampleMap : Quotient g.sample →
    Quotient (rowSetoid r a (n+t) (rawInsert r p W.val P)) :=
  Quotient.map (fun q : Fin t => intervalRow q.castSucc)
    (fun _ _ h => localSampleSetoid_lift r a p g W ht hδ P h)

omit [Finite R] in
theorem localSampleMap_opened (q : Fin (t+1)) :
    localSampleMap r a p g W ht hδ P (Quotient.mk g.sample (openedIndexFold ht q))=
      Quotient.mk _ (intervalRow q) := by
  apply Quotient.sound
  apply openedSampleSetoid_lift r a p W.val P
  rw [gramOpenedSampleSetoid_eq_comap_of_zero_deficit g W ht hδ]
  change g.sample.r (openedIndexFold ht (openedIndexFold ht q).castSucc) (openedIndexFold ht q)
  rw [openedIndexFold_castSucc]

 omit [Finite R] in
 theorem oldSampleMap_root :
    oldSampleMap r a p g W ht hδ P (oldRowRoot r a p P)=
      Quotient.mk _ (intervalRow (0 : Fin (t+1))) := by
  change Quotient.mk _ (rowEquiv (t:=t) p (Sum.inl (Sum.inr p)))=_
  rw [rowEquiv_boundary_zero]

 omit [Finite R] in
 theorem localSampleMap_root :
    localSampleMap r a p g W ht hδ P (EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht)=
      Quotient.mk _ (intervalRow (0 : Fin (t+1))) := by
  have h:=localSampleMap_opened r a p g W ht hδ P (0 : Fin (t+1))
  have hz : openedIndexFold ht (0 : Fin (t+1))=(⟨0,ht⟩ : Fin t) := by
    apply Fin.ext
    exact Nat.zero_mod t
  rw [hz] at h
  exact h

noncomputable def rowEncode : RowDomain r a p g ht P →
    Quotient (rowSetoid r a (n+t) (rawInsert r p W.val P)) :=
  Sum.elim (oldSampleMap r a p g W ht hδ P)
    (fun C => localSampleMap r a p g W ht hδ P C.val)

omit [Finite R] in
theorem rowEncode_right (C : Quotient g.sample) :
    rowEncode r a p g W ht hδ P (rowRight r a p g ht P C)=
      localSampleMap r a p g W ht hδ P C := by
  by_cases hc : C=EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht
  · subst C
    change rowEncode r a p g W ht hδ P
      (sharedRootRight (oldRowRoot r a p P) (EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht) (EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht))=_
    rw [sharedRootRight_root]
    exact (oldSampleMap_root r a p g W ht hδ P).trans
      (localSampleMap_root r a p g W ht hδ P).symm
  · change rowEncode r a p g W ht hδ P
      (sharedRootRight (oldRowRoot r a p P) (EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht) C)=_
    simp only [sharedRootRight,dite_eq_right hc,rowEncode,Sum.elim_inr]

noncomputable def rowDecode :
    Quotient (rowSetoid r a (n+t) (rawInsert r p W.val P)) →
      RowDomain r a p g ht P :=
  Quotient.lift (rowLabel r a p g ht P)
    (fun _ _ h => rowSetoid_le_label r a p g ht P W h)

omit [Finite R] in
theorem rowDecode_localSampleMap (C : Quotient g.sample) :
    rowDecode r a p g W ht P (localSampleMap r a p g W ht hδ P C)=
      rowRight r a p g ht P C := by
  induction C using Quotient.inductionOn with
  | h q =>
    change rowLabel r a p g ht P (intervalRow q.castSucc)=
      rowRight r a p g ht P (Quotient.mk g.sample q)
    rw [rowLabel_interval,openedIndexFold_castSucc]

omit [Finite R] in
theorem rowDecode_rowEncode (x : RowDomain r a p g ht P) :
    rowDecode r a p g W ht P (rowEncode r a p g W ht hδ P x)=x := by
  cases x with
  | inl C =>
    induction C using Quotient.inductionOn with
    | h x => exact rowLabel_old r a p g ht P x
  | inr C =>
    change rowDecode r a p g W ht P (localSampleMap r a p g W ht hδ P C.val)=Sum.inr C
    rw [rowDecode_localSampleMap]
    change sharedRootRight (oldRowRoot r a p P) (EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht) C.val=Sum.inr C
    simp only [sharedRootRight,dite_eq_right C.property]

omit [Finite R] in
theorem rowEncode_rowDecode
    (x : Quotient (rowSetoid r a (n+t) (rawInsert r p W.val P))) :
    rowEncode r a p g W ht hδ P (rowDecode r a p g W ht P x)=x := by
  induction x using Quotient.inductionOn with
  | h x =>
    obtain ⟨v,rfl⟩:=(rowEquiv (t:=t) p).surjective x
    cases v with
    | inl x =>
      change rowEncode r a p g W ht hδ P
        (rowLabel r a p g ht P (rowEquiv (t:=t) p (Sum.inl x)))=_
      rw [rowLabel_old]
      rfl
    | inr j =>
      change rowEncode r a p g W ht hδ P
        (rowLabel r a p g ht P (rowEquiv (t:=t) p (Sum.inr j)))=_
      rw [rowLabel_new,rowEncode_right,localSampleMap_opened,rowEquiv_new]

noncomputable def rowQuotientEquiv :
    Quotient (rowSetoid r a (n+t) (rawInsert r p W.val P)) ≃
      RowDomain r a p g ht P where
  toFun:=rowDecode r a p g W ht P
  invFun:=rowEncode r a p g W ht hδ P
  left_inv:=rowEncode_rowDecode r a p g W ht hδ P
  right_inv:=rowDecode_rowEncode r a p g W ht hδ P

 theorem rowQuotient_card :
    Nat.card (Quotient (rowSetoid r a (n+t) (rawInsert r p W.val P)))=
      Nat.card (Quotient (rowSetoid r a n P))+Nat.card (Quotient g.sample)-1 := by
  rw [Nat.card_congr (rowQuotientEquiv r a p g W ht hδ P)]
  exact sharedRootDomain_card (oldRowRoot r a p P) (EllipsoidFitting.Graph.VerticalRootPairGramWick.FreeInterval.localRowRoot g ht)
end Kernel
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_gram_deficit` -/

section

/-! A genuine leading insertion preserves the original Gaussian dimension
exponent for every stationary source. The constant source normalization
is retained; no independent source-kernel or deficit equation is supplied. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F R C : Type} [Finite R] [Finite C] {n t : ℕ}

noncomputable def dimensionDeficit (r : F→ℕ) (a : F→ R ⊕ Fin 2) (fc : F→ C)
    (U : Setoid C) (B n : ℕ) (P : RawPairing r n) : ℤ:=
  2*((B+n : ℕ) : ℤ)-2*(Nat.card (Quotient (rowSetoid r a n P)) : ℤ)-
    (Nat.card (Quotient (circleSetoid r fc n U P)) : ℤ)

 theorem leading_rawInsert_deficit (r : F→ℕ) (a : F→ R ⊕ Fin 2) (fc : F→ C)
    (U : Setoid C) (B : ℕ) (p : Fin (n+1)) (g : GramWickPattern t)
    (W : GramPatternPairing g) (ht : 0< t) (hδ : gramDimensionDeficit g=0) (P : RawPairing r n) :
    dimensionDeficit r a fc U B (n+t) (rawInsert r p W.val P)=dimensionDeficit r a fc U B n P:=by
  have hr:=rowQuotient_card r a p g W ht hδ P
  have hc:=circleQuotient_card r fc U p W.val P
  have hm : gramCoordinateSetoid W.val=g.coordinate:=
    congrArg GramWickPattern.coordinate (gramMinimalPattern_eq_of_zero_deficit g W ht hδ)
  rw [hm] at hc
  let : Nonempty (Quotient g.sample):=⟨VerticalRootPairGramWick.FreeInterval.localRowRoot g ht⟩
  have hpos : 0< Nat.card (Quotient g.sample):=Nat.card_pos
  have hs : 1≤ Nat.card (Quotient (rowSetoid r a n P))+Nat.card (Quotient g.sample):=by omega
  unfold dimensionDeficit
  rw [hr,hc,Nat.cast_sub hs]
  have hz:=hδ
  unfold gramDimensionDeficit at hz
  push_cast at hz ⊢
  omega

end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_gram_label_product` -/

section

/-! Exact numerical labels of a stationary leading insertion. The old
and local row labels share one literal sample root; coordinate labels
are independent. This is a computed equivalence of full finite label
domains, allowing every unrelated numerical coincidence. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram
variable {F R C : Type} {n t d m : ℕ}

abbrev NumericalLabels (r : F→ℕ) (a : F→ R ⊕ Fin 2) (fc : F→ C)
    (U : Setoid C) (n : ℕ) (P : RawPairing r n) (d m : ℕ) :=
  (Quotient (rowSetoid r a n P)→ Fin m)×(Quotient (circleSetoid r fc n U P)→ Fin d)

section Product
variable [Finite R] (r : F→ℕ) (a : F→ R ⊕ Fin 2) (fc : F→ C) (U : Setoid C)
  (p : Fin (n+1)) (g : GramWickPattern t) (W : GramPatternPairing g)
  (ht : 0< t) (hδ : gramDimensionDeficit g=0) (P : RawPairing r n)

structure LeadingNumericalLabels where
  old : NumericalLabels r a fc U n P d m
  row : Quotient g.sample→ Fin m
  circle : Quotient (gramCoordinateSetoid W.val)→ Fin d
  root : old.1 (oldRowRoot r a p P)=row (VerticalRootPairGramWick.FreeInterval.localRowRoot g ht)

omit [Finite R] in
@[ext] theorem LeadingNumericalLabels.ext
    {X Y : LeadingNumericalLabels r a fc U p g W ht P (d:=d) (m:=m)}
    (ho : X.old=Y.old) (hr : X.row=Y.row) (hc : X.circle=Y.circle) : X=Y:=by
  cases X
  cases Y
  cases ho
  cases hr
  cases hc
  rfl

noncomputable def splitNumericalLabels
    (X : NumericalLabels r a fc U (n+t) (rawInsert r p W.val P) d m) :
    LeadingNumericalLabels r a fc U p g W ht P (d:=d) (m:=m) where
  old:=(fun q=>X.1 ((rowQuotientEquiv r a p g W ht hδ P).symm (.inl q)),
    fun c=>X.2 ((circleQuotientEquiv r fc U p W.val P).symm (.inl c)))
  row q:=X.1 ((rowQuotientEquiv r a p g W ht hδ P).symm (rowRight r a p g ht P q))
  circle c:=X.2 ((circleQuotientEquiv r fc U p W.val P).symm (.inr c))
  root:=by rw [rowRight,sharedRootRight_root]

noncomputable def mergeNumericalLabels
    (X : LeadingNumericalLabels r a fc U p g W ht P (d:=d) (m:=m)) :
    NumericalLabels r a fc U (n+t) (rawInsert r p W.val P) d m:=
  (fun q=>Sum.elim X.old.1 (fun c=>X.row c.val) ((rowQuotientEquiv r a p g W ht hδ P) q),
    fun c=>Sum.elim X.old.2 X.circle ((circleQuotientEquiv r fc U p W.val P) c))

 omit [Finite R] in
 theorem split_mergeNumericalLabels
    (X : LeadingNumericalLabels r a fc U p g W ht P (d:=d) (m:=m)) :
    splitNumericalLabels r a fc U p g W ht hδ P
      (mergeNumericalLabels r a fc U p g W ht hδ P X)=X:=by
  apply LeadingNumericalLabels.ext
  · apply Prod.ext <;> funext q <;>
      simp only [splitNumericalLabels,mergeNumericalLabels,Equiv.apply_symm_apply,Sum.elim_inl]
  · funext q
    change Sum.elim X.old.1 (fun c=>X.row c.val)
      ((rowQuotientEquiv r a p g W ht hδ P)
        ((rowQuotientEquiv r a p g W ht hδ P).symm (rowRight r a p g ht P q)))=X.row q
    rw [Equiv.apply_symm_apply]
    by_cases hq : q=VerticalRootPairGramWick.FreeInterval.localRowRoot g ht
    · subst q
      rw [rowRight,sharedRootRight_root]
      exact X.root
    · simp only [rowRight,sharedRootRight,dite_eq_right hq,Sum.elim_inr]
  · funext c
    simp only [splitNumericalLabels,mergeNumericalLabels,Equiv.apply_symm_apply,Sum.elim_inr]

 omit [Finite R] in
 theorem merge_splitNumericalLabels
    (X : NumericalLabels r a fc U (n+t) (rawInsert r p W.val P) d m) :
    mergeNumericalLabels r a fc U p g W ht hδ P
      (splitNumericalLabels r a fc U p g W ht hδ P X)=X:=by
  apply Prod.ext
  · funext q
    obtain ⟨v,rfl⟩:=(rowQuotientEquiv r a p g W ht hδ P).symm.surjective q
    cases v with
    | inl q=>simp only [mergeNumericalLabels,splitNumericalLabels,Equiv.apply_symm_apply,Sum.elim_inl]
    | inr q=>
      simp only [mergeNumericalLabels,splitNumericalLabels,Equiv.apply_symm_apply,Sum.elim_inr]
      change X.1 ((rowQuotientEquiv r a p g W ht hδ P).symm (rowRight r a p g ht P q.val))=_
      simp only [rowRight,sharedRootRight,dite_eq_right q.property]
  · funext c
    obtain ⟨v,rfl⟩:=(circleQuotientEquiv r fc U p W.val P).symm.surjective c
    cases v <;> simp only [mergeNumericalLabels,splitNumericalLabels,Equiv.apply_symm_apply,
      Sum.elim_inl,Sum.elim_inr]

noncomputable def leadingNumericalLabelsEquiv :
    NumericalLabels r a fc U (n+t) (rawInsert r p W.val P) d m≃
      LeadingNumericalLabels r a fc U p g W ht P (d:=d) (m:=m) where
  toFun:=splitNumericalLabels r a fc U p g W ht hδ P
  invFun:=mergeNumericalLabels r a fc U p g W ht hδ P
  left_inv:=merge_splitNumericalLabels r a fc U p g W ht hδ P
  right_inv:=split_mergeNumericalLabels r a fc U p g W ht hδ P

end Product
end EllipsoidFitting.Graph.StationaryGramSource

end

/-! ## `source_gram_label_coordinates` -/

section

/-! Literal coordinates of the exact stationary label product. Retained
source injections and output-circle weights can be checked on these
point equalities; no source validity or numerical reader is assumed. -/
open scoped Classical
namespace EllipsoidFitting.Graph.StationaryGramSource
open InitialWrapHermite CompressedLiftGram FinitePartitionCycles
variable {F R C : Type} {n t d m : ℕ}
section Coordinates
variable [Finite R] (r : F→ℕ) (a : F→ R ⊕ Fin 2) (fc : F→ C) (U : Setoid C)
  (p : Fin (n+1)) (g : GramWickPattern t) (W : GramPatternPairing g)
  (ht : 0< t) (hδ : gramDimensionDeficit g=0) (P : RawPairing r n)

 omit [Finite R] in
 theorem rowQuotient_old (x : PhysicalRow R n) :
    rowQuotientEquiv r a p g W ht hδ P
      (Quotient.mk _ (rowEquiv (t:=t) p (.inl x)))=.inl (Quotient.mk _ x):=
  rowLabel_old r a p g ht P x

 omit [Finite R] in
 theorem rowQuotient_interval (q : Fin (t+1)) :
    rowQuotientEquiv r a p g W ht hδ P
      (Quotient.mk _ (.inr (intervalPosition p q)))=
        rowRight r a p g ht P (Quotient.mk g.sample (openedIndexFold ht q)):=
  rowLabel_interval r a p g ht P q

 omit [Finite R] in
 theorem rowQuotient_symm_old (x : PhysicalRow R n) :
    (rowQuotientEquiv r a p g W ht hδ P).symm (.inl (Quotient.mk _ x))=
      Quotient.mk _ (rowEquiv (t:=t) p (.inl x)):=by
  have h:=congrArg (rowQuotientEquiv r a p g W ht hδ P).symm
    (rowQuotient_old r a p g W ht hδ P x)
  simpa only [Equiv.symm_apply_apply] using h.symm

 omit [Finite R] in
 theorem rowQuotient_symm_interval (q : Fin (t+1)) :
    (rowQuotientEquiv r a p g W ht hδ P).symm
      (rowRight r a p g ht P (Quotient.mk g.sample (openedIndexFold ht q)))=
        Quotient.mk _ (.inr (intervalPosition p q)):=by
  have h:=congrArg (rowQuotientEquiv r a p g W ht hδ P).symm
    (rowQuotient_interval r a p g W ht hδ P q)
  simpa only [Equiv.symm_apply_apply] using h.symm

 theorem circleQuotient_old (c : PhysicalCircle C n) :
    circleQuotientEquiv r fc U p W.val P
      (Quotient.mk _ (circleEquiv (t:=t) p (.inl c)))=.inl (Quotient.mk _ c):=
  quotientCircleLabel_old r fc U p W.val P c

 theorem circleQuotient_interval (c : GramCoordinateOccurrence t) :
    circleQuotientEquiv r fc U p W.val P
      (Quotient.mk _ (circleEquiv (t:=t) p (.inr c)))=.inr (Quotient.mk _ c):=
  quotientCircleLabel_new r fc U p W.val P c

 theorem circleQuotient_symm_old (c : PhysicalCircle C n) :
    (circleQuotientEquiv r fc U p W.val P).symm (.inl (Quotient.mk _ c))=
      Quotient.mk _ (circleEquiv (t:=t) p (.inl c)):=by
  have h:=congrArg (circleQuotientEquiv r fc U p W.val P).symm
    (circleQuotient_old r fc U p g W P c)
  simpa only [Equiv.symm_apply_apply] using h.symm

 theorem circleQuotient_symm_interval (c : GramCoordinateOccurrence t) :
    (circleQuotientEquiv r fc U p W.val P).symm (.inr (Quotient.mk _ c))=
      Quotient.mk _ (circleEquiv (t:=t) p (.inr c)):=by
  have h:=congrArg (circleQuotientEquiv r fc U p W.val P).symm
    (circleQuotient_interval r fc U p g W P c)
  simpa only [Equiv.symm_apply_apply] using h.symm

 omit [Finite R] in
 theorem splitNumericalLabels_old_row
    (X : NumericalLabels r a fc U (n+t) (rawInsert r p W.val P) d m) (x : PhysicalRow R n) :
    (splitNumericalLabels r a fc U p g W ht hδ P X).old.1 (Quotient.mk _ x)=
      X.1 (Quotient.mk _ (rowEquiv (t:=t) p (.inl x))):=by
  change X.1 ((rowQuotientEquiv r a p g W ht hδ P).symm (.inl (Quotient.mk _ x)))=_
  rw [rowQuotient_symm_old]

 omit [Finite R] in
 theorem splitNumericalLabels_interval_row
    (X : NumericalLabels r a fc U (n+t) (rawInsert r p W.val P) d m) (q : Fin (t+1)) :
    (splitNumericalLabels r a fc U p g W ht hδ P X).row
      (Quotient.mk g.sample (openedIndexFold ht q))=
        X.1 (Quotient.mk _ (.inr (intervalPosition p q))):=by
  change X.1 ((rowQuotientEquiv r a p g W ht hδ P).symm
    (rowRight r a p g ht P (Quotient.mk g.sample (openedIndexFold ht q))))=_
  rw [rowQuotient_symm_interval]

 omit [Finite R] in
 theorem splitNumericalLabels_old_circle
    (X : NumericalLabels r a fc U (n+t) (rawInsert r p W.val P) d m) (c : PhysicalCircle C n) :
    (splitNumericalLabels r a fc U p g W ht hδ P X).old.2 (Quotient.mk _ c)=
      X.2 (Quotient.mk _ (circleEquiv (t:=t) p (.inl c))):=by
  change X.2 ((circleQuotientEquiv r fc U p W.val P).symm (.inl (Quotient.mk _ c)))=_
  rw [circleQuotient_symm_old]

 omit [Finite R] in
 theorem splitNumericalLabels_interval_circle
    (X : NumericalLabels r a fc U (n+t) (rawInsert r p W.val P) d m)
    (c : GramCoordinateOccurrence t) :
    (splitNumericalLabels r a fc U p g W ht hδ P X).circle (Quotient.mk _ c)=
      X.2 (Quotient.mk _ (circleEquiv (t:=t) p (.inr c))):=by
  change X.2 ((circleQuotientEquiv r fc U p W.val P).symm (.inr (Quotient.mk _ c)))=_
  rw [circleQuotient_symm_interval]
end Coordinates
end EllipsoidFitting.Graph.StationaryGramSource

end
