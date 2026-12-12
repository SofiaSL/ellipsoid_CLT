import graph.offdiag.schur.terminal
import graph.stationary.source_terminal_singleton_labels

/-!
# Run

This module collects the following parts, each in its own section:

- `run_writer`: One literal chronological site unifies interior and right-boundary singleton surgery. A whole run is written tail first at that fixed site; the virtual boundary automatically becomes an interior edge 
- `run_stability`: The unified original writer preserves the exact singleton status of EVERY retained physical row. Its literal chronological row embedding is computed from the chosen site, independently of source kerne
- `run_equiv`: Complete independent fiber of a fixed chronological singleton run. The true reader repeatedly uses the computed singleton primitive; it recovers every orientation, every sample label and the full prop
-/

/-! ## `run_writer` -/

section

/-! One literal chronological site unifies interior and right-boundary
singleton surgery. A whole run is written tail first at that fixed site;
the virtual boundary automatically becomes an interior edge when the
tail is nonempty. All tokens are the genuine independent orientations
and numerical sample labels, with no stored insertion addresses. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
open VerticalRootPairGramWick.FreeInterval
variable {I : Type} [Fintype I] {n d m : ℕ}
section Unified
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)

omit [Fintype I] in
def singletonSiteRow (i : Fin (n+1)) : StationaryGramSource.PhysicalRow (RetainedRow τ l b) (n+1):=
  .inr ⟨i.val+1,by have h:=i.isLt;omega⟩

 omit [Fintype I] in
 theorem singletonSiteRow_internal (i : Fin (n+1)) (hi : i.val< n) :
    StationaryGramSource.singletonRowEquiv (R:=RetainedRow τ l b) (⟨i.val,hi⟩ : Fin n) (.inr (0 : Fin 1))=
      singletonSiteRow τ l b i:=by
  change StationaryGramSource.rowEquiv (t:=1) (⟨i.val,hi⟩ : Fin n).castSucc (.inr (0 : Fin 1))=_
  rw [StationaryGramSource.rowEquiv_new]
  apply congrArg Sum.inr
  apply Fin.ext
  rfl

 omit [Fintype I] in
 theorem singletonSiteRow_terminal (i : Fin (n+1)) (hi : ¬i.val< n) :
    StationaryGramSource.terminalRowEquiv (RetainedRow τ l b) n (.inr (0 : Fin 1))=
      singletonSiteRow τ l b i:=by
  rw [StationaryGramSource.terminalRowEquiv_new]
  apply congrArg Sum.inr
  apply Fin.ext
  change n+1=i.val+1
  have h:=i.isLt
  omega

abbrev UnifiedSingletonOutput (i : Fin (n+1)):=
  {X : ProperChartWord τ l s b (n+1) d m //
    StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b)
      (retainedAttachment τ l b) X.1 (singletonSiteRow τ l b i)}

noncomputable def unifiedSingletonEquiv (i : Fin (n+1)) :
    SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)≃
      UnifiedSingletonOutput τ l s b i (d:=d) (m:=m):=by
  by_cases hi : i.val< n
  · let e : Fin n:=⟨i.val,hi⟩
    refine (singletonPrimitiveEquiv τ l s b e).trans (Equiv.subtypeEquivRight (fun X=>?_))
    change (∀v,(StationaryGramSource.rowSetoid (retainedDegree τ l s b)
      (retainedAttachment τ l b) (n+1) X.1).r v
      (StationaryGramSource.singletonRowEquiv e (.inr (0 : Fin 1)))→
      v=StationaryGramSource.singletonRowEquiv e (.inr (0 : Fin 1)))↔_
    rw [singletonSiteRow_internal τ l b i hi]
    rfl
  · refine (terminalSingletonPrimitiveEquiv τ l s b).trans (Equiv.subtypeEquivRight (fun X=>?_))
    change (∀v,(StationaryGramSource.rowSetoid (retainedDegree τ l s b)
      (retainedAttachment τ l b) (n+1) X.1).r v
      (StationaryGramSource.terminalRowEquiv (RetainedRow τ l b) n (.inr (0 : Fin 1)))→
      v=StationaryGramSource.terminalRowEquiv (RetainedRow τ l b) n (.inr (0 : Fin 1)))↔_
    rw [singletonSiteRow_terminal τ l b i hi]
    rfl

noncomputable def unifiedSingletonWord (i : Fin (n+1))
    (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) : ProperChartWord τ l s b (n+1) d m:=
  (unifiedSingletonEquiv τ l s b i X).val

 omit [Fintype I] in
 theorem unifiedSingletonWord_injective (i : Fin (n+1)) :
    Function.Injective (unifiedSingletonWord τ l s b i (d:=d) (m:=m)):=by
  intro X Y h
  exact (unifiedSingletonEquiv τ l s b i).injective (Subtype.ext h)

 omit [Fintype I] in
 theorem unifiedSingletonWord_singleton (i : Fin (n+1))
    (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) :
    StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b)
      (retainedAttachment τ l b) (unifiedSingletonWord τ l s b i X).1 (singletonSiteRow τ l b i):=
  (unifiedSingletonEquiv τ l s b i X).property

abbrev SingletonToken (m : ℕ):=Equiv.Perm (Fin 2)×Fin m

noncomputable def singletonRunWriter (i : Fin (n+1)) :
    (h : ℕ)→(Fin h→ SingletonToken m)→ ProperChartWord τ l s b n d m→ ProperChartWord τ l s b (n+h) d m
  | 0,_,X=>X
  | h+1,t,X=>unifiedSingletonWord τ l s b
      (Fin.castLE (by omega : n+1≤ n+h+1) i)
      ((t 0).1,(singletonRunWriter i h (fun j=>t j.succ) X,(t 0).2))

 omit [Fintype I] in
 theorem singletonRunWriter_zero (i : Fin (n+1)) (t : Fin 0→ SingletonToken m)
    (X : ProperChartWord τ l s b n d m) : singletonRunWriter τ l s b i 0 t X=X:=rfl

 omit [Fintype I] in
 theorem singletonRunWriter_joint_injective (i : Fin (n+1)) (h : ℕ) :
    Function.Injective (fun X : (Fin h→ SingletonToken m)×ProperChartWord τ l s b n d m=>
      singletonRunWriter τ l s b i h X.1 X.2):=by
  induction h with
  | zero=>
    rintro ⟨t,X⟩ ⟨u,Y⟩ h
    apply Prod.ext
    · funext j
      exact Fin.elim0 j
    · exact h
  | succ h ih=>
    rintro ⟨t,X⟩ ⟨u,Y⟩ he
    have hs:=unifiedSingletonWord_injective τ l s b
      (Fin.castLE (by omega : n+1≤ n+h+1) i) he
    have hπ:=congrArg Prod.fst hs
    have hr:=congrArg (fun Z : SingletonPrimitiveInput τ l s b (n:=n+h) (d:=d) (m:=m)=>Z.2.1) hs
    have hv:=congrArg (fun Z : SingletonPrimitiveInput τ l s b (n:=n+h) (d:=d) (m:=m)=>Z.2.2) hs
    have ht : ((fun j : Fin h=>t j.succ),X)=((fun j : Fin h=>u j.succ),Y):=ih hr
    have htail:=congrArg Prod.fst ht
    have hX:=congrArg Prod.snd ht
    apply Prod.ext
    · funext j
      refine Fin.cases ?_ (fun k=>?_) j
      · exact Prod.ext hπ hv
      · exact congrFun htail k
    · exact hX
end Unified
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `run_stability` -/

section

/-! The unified original writer preserves the exact singleton status of
EVERY retained physical row. Its literal chronological row embedding is
computed from the chosen site, independently of source kernels or labels.
This is the stability needed by the full strip reader. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n d m : ℕ}
section Stability
variable (τ : I→ FramedShape) (l : I→ℕ) (s : I→ Fin 2) (b : I)

omit [Fintype I] in
def singletonRetainedRow (i : Fin (n+1)) :
    StationaryGramSource.PhysicalRow (RetainedRow τ l b) n→
      StationaryGramSource.PhysicalRow (RetainedRow τ l b) (n+1)
  | .inl r=>.inl r
  | .inr j=>.inr ⟨if i.val< j.val then j.val+1 else j.val,by
      have hj:=j.isLt;split_ifs <;> omega⟩

 omit [Fintype I] in
 theorem singletonRetainedRow_internal (i : Fin (n+1)) (hi : i.val< n)
    (v : StationaryGramSource.PhysicalRow (RetainedRow τ l b) n) :
    StationaryGramSource.singletonRowEquiv (⟨i.val,hi⟩ : Fin n) (.inl v)=
      singletonRetainedRow τ l b i v:=by
  cases v with
  | inl r=>rfl
  | inr j=>
    change StationaryGramSource.rowEquiv (t:=1) (⟨i.val,hi⟩ : Fin n).castSucc (.inl (.inr j))=_
    rw [StationaryGramSource.rowEquiv_walk]
    apply congrArg Sum.inr
    apply Fin.ext
    rfl

 omit [Fintype I] in
 theorem singletonRetainedRow_terminal (i : Fin (n+1)) (hi : ¬i.val< n)
    (v : StationaryGramSource.PhysicalRow (RetainedRow τ l b) n) :
    StationaryGramSource.terminalRowEquiv (RetainedRow τ l b) n (.inl v)=
      singletonRetainedRow τ l b i v:=by
  cases v with
  | inl r=>rfl
  | inr j=>
    rw [StationaryGramSource.terminalRowEquiv_walk]
    apply congrArg Sum.inr
    apply Fin.ext
    change j.val=(if i.val< j.val then j.val+1 else j.val)
    rw [ite_eq_right (by have hi':=i.isLt;have hj:=j.isLt;omega)]

 omit [Fintype I] in
 theorem unifiedSingletonWord_internal (i : Fin (n+1)) (hi : i.val< n)
    (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) :
    unifiedSingletonWord τ l s b i X=singletonPrimitiveWord τ l s b (⟨i.val,hi⟩ : Fin n) X:=by
  unfold unifiedSingletonWord unifiedSingletonEquiv
  simp only [dite_eq_left hi,Equiv.trans_apply]
  rfl

 omit [Fintype I] in
 theorem unifiedSingletonWord_terminal (i : Fin (n+1)) (hi : ¬i.val< n)
    (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m)) :
    unifiedSingletonWord τ l s b i X=terminalSingletonPrimitiveWord τ l s b X:=by
  unfold unifiedSingletonWord unifiedSingletonEquiv
  simp only [dite_eq_right hi,Equiv.trans_apply]
  rfl

 omit [Fintype I] in
 theorem unifiedSingletonWord_old_singleton_iff (i : Fin (n+1))
    (X : SingletonPrimitiveInput τ l s b (n:=n) (d:=d) (m:=m))
    (v : StationaryGramSource.PhysicalRow (RetainedRow τ l b) n) :
    StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b) (retainedAttachment τ l b)
      (unifiedSingletonWord τ l s b i X).1 (singletonRetainedRow τ l b i v)↔
    StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b) (retainedAttachment τ l b) X.2.1.1 v:=by
  by_cases hi : i.val< n
  · rw [unifiedSingletonWord_internal τ l s b i hi X,←singletonRetainedRow_internal τ l b i hi v]
    exact StationaryGramSource.singletonPhysicalRow_old_iff (retainedDegree τ l s b)
      (retainedAttachment τ l b) (⟨i.val,hi⟩ : Fin n) X.1 X.2.1.1 v
  · rw [unifiedSingletonWord_terminal τ l s b i hi X,←singletonRetainedRow_terminal τ l b i hi v]
    exact StationaryGramSource.terminalPhysicalRow_old_iff (retainedDegree τ l s b)
      (retainedAttachment τ l b) (rightBoundaryEmbedding τ l b) (rightBoundaryFactor_degree τ l s b)
      (rightBoundaryFactor_attachment τ l b) (rightBoundaryAttachment_exhaustive τ l b) X.1 X.2.1.1 v
end Stability
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end

/-! ## `run_equiv` -/

section

/-! Complete independent fiber of a fixed chronological singleton run.
The true reader repeatedly uses the computed singleton primitive; it
recovers every orientation, every sample label and the full proper lower
word. The output predicate refers only to original generated singleton
rows, not a desired reconstruction property. -/
open scoped Classical
namespace EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary
open InitialWrapHermite
variable {I : Type} [Fintype I] {n d m : ℕ}
section Run
variable (τ : I → FramedShape) (l : I → ℕ) (s : I → Fin 2) (b : I)

omit [Fintype I] in
def singletonRunSiteRow (i : Fin (n+1)) {h : ℕ} (j : Fin h) :
    StationaryGramSource.PhysicalRow (RetainedRow τ l b) (n+h):=
  .inr ⟨i.val+1+j.val,by have hi:=i.isLt;have hj:=j.isLt;omega⟩

 omit [Fintype I] in
 theorem singletonRunSiteRow_zero (i : Fin (n+1)) (h : ℕ) :
    singletonRunSiteRow τ l b i (0 : Fin (h+1))=
      singletonSiteRow τ l b (Fin.castLE (by omega : n+1 ≤ n+h+1) i):=by
  apply congrArg Sum.inr
  apply Fin.ext
  change i.val+1+0=i.val+1
  omega

 omit [Fintype I] in
 theorem singletonRunSiteRow_succ (i : Fin (n+1)) (h : ℕ) (j : Fin h) :
    singletonRetainedRow τ l b (Fin.castLE (by omega : n+1 ≤ n+h+1) i)
      (singletonRunSiteRow τ l b i j)=singletonRunSiteRow τ l b i j.succ:=by
  apply congrArg Sum.inr
  apply Fin.ext
  change (if i.val < i.val+1+j.val then (i.val+1+j.val)+1 else i.val+1+j.val)=i.val+1+(j.val+1)
  rw [ite_eq_left (by omega)]
  omega

abbrev SingletonRunOutput (i : Fin (n+1)) (h : ℕ):=
  {X : ProperChartWord τ l s b (n+h) d m //∀j : Fin h,
    StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b)
      (retainedAttachment τ l b) X.1 (singletonRunSiteRow τ l b i j)}

 omit [Fintype I] in
 theorem singletonRunWriter_singletons (i : Fin (n+1)) (h : ℕ)
    (t : Fin h → SingletonToken m) (X : ProperChartWord τ l s b n d m) :
    ∀j : Fin h,StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b)
      (retainedAttachment τ l b) (singletonRunWriter τ l s b i h t X).1 (singletonRunSiteRow τ l b i j):=by
  induction h with
  | zero=>intro j;exact Fin.elim0 j
  | succ h ih=>
    intro j
    let i' : Fin (n+h+1):=Fin.castLE (by omega) i
    let Z : SingletonPrimitiveInput τ l s b (n:=n+h) (d:=d) (m:=m):=
      ((t 0).1,(singletonRunWriter τ l s b i h (fun k=>t k.succ) X,(t 0).2))
    change StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b)
      (retainedAttachment τ l b) (unifiedSingletonWord τ l s b i' Z).1 (singletonRunSiteRow τ l b i j)
    refine Fin.cases ?_ (fun k=>?_) j
    · rw [singletonRunSiteRow_zero τ l b i h]
      exact unifiedSingletonWord_singleton τ l s b i' Z
    · rw [←singletonRunSiteRow_succ τ l b i h k]
      apply (unifiedSingletonWord_old_singleton_iff τ l s b i' Z _).mpr
      exact ih (fun k=>t k.succ) k

noncomputable def singletonRunOutput (i : Fin (n+1)) (h : ℕ)
    (X : (Fin h → SingletonToken m)×ProperChartWord τ l s b n d m) :
    SingletonRunOutput τ l s b i h (d:=d) (m:=m):=
  ⟨singletonRunWriter τ l s b i h X.1 X.2,singletonRunWriter_singletons τ l s b i h X.1 X.2⟩

 omit [Fintype I] in
 theorem singletonRunOutput_injective (i : Fin (n+1)) (h : ℕ) :
    Function.Injective (singletonRunOutput τ l s b i h (d:=d) (m:=m)):=by
  intro X Y hXY
  exact singletonRunWriter_joint_injective τ l s b i h (congrArg Subtype.val hXY)

 omit [Fintype I] in
 theorem singletonRunOutput_surjective (i : Fin (n+1)) (h : ℕ) :
    Function.Surjective (singletonRunOutput τ l s b i h (d:=d) (m:=m)):=by
  induction h with
  | zero=>
    rintro ⟨Y,hY⟩
    refine ⟨((fun j=>Fin.elim0 j),Y),?_⟩
    apply Subtype.ext
    rfl
  | succ h ih=>
    rintro ⟨Y,hY⟩
    let i' : Fin (n+h+1):=Fin.castLE (by omega) i
    have hhead : StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b)
        (retainedAttachment τ l b) Y.1 (singletonSiteRow τ l b i'):=by
      have hh:=hY 0
      rw [singletonRunSiteRow_zero τ l b i h] at hh
      exact hh
    let Z:=(unifiedSingletonEquiv τ l s b i').symm ⟨Y,hhead⟩
    have hZ : unifiedSingletonWord τ l s b i' Z=Y:=
      congrArg Subtype.val ((unifiedSingletonEquiv τ l s b i').apply_symm_apply ⟨Y,hhead⟩)
    have htail : ∀j : Fin h,StationaryGramSource.PhysicalRowSingleton (retainedDegree τ l s b)
        (retainedAttachment τ l b) Z.2.1.1 (singletonRunSiteRow τ l b i j):=by
      intro j
      apply (unifiedSingletonWord_old_singleton_iff τ l s b i' Z _).mp
      rw [hZ,singletonRunSiteRow_succ τ l b i h j]
      exact hY j.succ
    obtain ⟨⟨t,X⟩,hX⟩:=ih ⟨Z.2.1,htail⟩
    have hword : singletonRunWriter τ l s b i h t X=Z.2.1:=congrArg Subtype.val hX
    let v : Fin (h+1) → SingletonToken m := Fin.cons (Z.1,Z.2.2) t
    refine ⟨(v,X),?_⟩
    apply Subtype.ext
    change unifiedSingletonWord τ l s b i'
      ((v 0).1,
      (singletonRunWriter τ l s b i h (fun k=>v k.succ) X,
        (v 0).2))=Y
    simp only [v,Fin.cons_zero,Fin.cons_succ]
    rw [hword]
    exact hZ

noncomputable def singletonRunEquiv (i : Fin (n+1)) (h : ℕ) :
    (Fin h → SingletonToken m)×ProperChartWord τ l s b n d m≃
      SingletonRunOutput τ l s b i h (d:=d) (m:=m):=
  Equiv.ofBijective (singletonRunOutput τ l s b i h)
    ⟨singletonRunOutput_injective τ l s b i h,singletonRunOutput_surjective τ l s b i h⟩
end Run
end EllipsoidFitting.Graph.CompressedLiftGram.SchurSourcePhysical.Stationary

end
